use std::cell::Cell;
use std::fmt::Display;

use gc_arena::{Collect, Mutation, barrier::Unlock};
pub use gc_arena::Gc;

use crate::types::{Functor, PrologTerm};

thread_local! {
    /// Thread-local counter for generating unique reference IDs
    static REF_COUNTER: Cell<usize> = Cell::new(0);
}

/// A reference cell that represents an unbound variable
/// Can later be bound to a HeapValue
#[derive(Debug, Collect)]
#[collect(no_drop)]
pub struct Ref<'gc> {
    /// Unique identifier for this reference (immutable)
    pub(crate) index: usize,
    /// Optional resolved value (mutable via Lock)
    resolved: gc_arena::lock::Lock<Option<Gc<'gc, HeapValue<'gc>>>>,
}

impl<'gc> Ref<'gc> {
    /// Create a new unbound reference with a unique index
    pub fn new() -> Self {
        let index = REF_COUNTER.with(|counter| {
            let current = counter.get();
            counter.set(current + 1);
            current
        });
        Ref {
            index,
            resolved: gc_arena::lock::Lock::new(None),
        }
    }
}

/// Heap-allocated Prolog value (either a reference or a term)
#[derive(Debug, Collect)]
#[collect(no_drop)]
pub enum HeapValue<'gc> {
    PrimInt(i64),
    /// An unbound or bound reference
    Ref(Ref<'gc>),
    /// A compound term with functor and arguments
    Term(&'static Functor, Box<[Gc<'gc, HeapValue<'gc>>]>),
}

impl<'gc> HeapValue<'gc> {
    /// Dereference a value by following reference chains
    /// Returns the final non-reference value or the unbound reference
    pub fn deref(this: Gc<'gc, HeapValue<'gc>>) -> Gc<'gc, HeapValue<'gc>> {
        if let HeapValue::Ref(ref_) = &*this {
            if let Some(resolved) = ref_.resolved.get() {
                return HeapValue::deref(resolved);
            }
        }
        this
    }

    /// Bind a reference to a value
    /// The value must not be another reference (use unify for that)
    pub fn ref_resolve_to(
        this: Gc<'gc, HeapValue<'gc>>,
        val: Gc<'gc, HeapValue<'gc>>,
        mc: &Mutation<'gc>,
    ) {
        if let HeapValue::Ref(ref_) = &*this {
            // Trigger write barrier
            let _ = Gc::write(mc, this);
            // Safe to unlock since write barrier has been triggered
            let prev = unsafe { ref_.resolved.unlock_unchecked() }.replace(Some(val));
            debug_assert!(prev.is_none(), "Reference is already resolved");
        } else {
            unreachable!("ref_resolve_to called on non-reference")
        }
    }

    /// Unbind a reference (used during backtracking)
    pub fn ref_rewind(this: Gc<'gc, HeapValue<'gc>>, mc: &Mutation<'gc>) {
        if let HeapValue::Ref(ref_) = &*this {
            // Trigger write barrier
            let _ = Gc::write(mc, this);
            // Safe to unlock since write barrier has been triggered
            unsafe { ref_.resolved.unlock_unchecked() }.set(None);
        } else {
            unreachable!("ref_rewind called on non-reference")
        }
    }

    /// Convert a heap value back to a PrologTerm for display
    pub fn to_term(this: Gc<'gc, HeapValue<'gc>>) -> PrologTerm {
        match &*this {
            HeapValue::Ref(ref_) => {
                if let Some(resolved) = ref_.resolved.get() {
                    HeapValue::to_term(resolved)
                } else {
                    // Unbound variable
                    PrologTerm::Var(format!("_{}", ref_.index))
                }
            }
            HeapValue::Term(ftor, args) => {
                let arg_terms = args.iter().map(|arg| HeapValue::to_term(*arg)).collect();
                PrologTerm::Compound(ftor.name.clone(), arg_terms)
            }
            HeapValue::PrimInt(n) => PrologTerm::Int(*n),
        }
    }
}

impl Display for HeapValue<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            HeapValue::Ref(ref_) => match ref_.resolved.get() {
                Some(resolved) => write!(f, "{}", resolved),
                None => write!(f, "_{}", ref_.index),
            },
            HeapValue::Term(ftor, args) => {
                // special functors
                if ftor.name == "[|]" && args.len() == 2 {
                    return print_list(args[0], args[1], f);
                }
                write!(f, "{}", ftor.name)?;
                if !args.is_empty() {
                    write!(f, "(")?;
                    for (i, arg) in args.iter().enumerate() {
                        write!(f, "{}", arg)?;
                        if i < args.len() - 1 {
                            write!(f, ", ")?;
                        }
                    }
                    write!(f, ")")
                } else {
                    Ok(())
                }
            },
            HeapValue::PrimInt(n) => write!(f, "{}", n),
        }
    }
}

fn print_list<'gc>(car: Gc<'gc, HeapValue<'gc>>, mut cdr: Gc<'gc, HeapValue<'gc>>, f: &mut std::fmt::Formatter<'_>)  -> std::fmt::Result {
    write!(f, "[")?;
    write!(f, "{}", car)?;
    loop {
        match &*cdr {
            HeapValue::Term(ftor, args) if ftor.name == "[|]" && args.len() == 2 => {
                write!(f, ", ")?;
                write!(f, "{}", args[0])?;
                cdr = args[1];
            }
            HeapValue::Term(ftor, args) if ftor.name == "[]" && args.is_empty() => {
                break;
            }
            _ => {
                write!(f, " | {}", cdr)?;
                break;
            }
        }
    }
    write!(f, "]")
}

/// Pointer formatting shows raw variable names (for debugging)
impl std::fmt::Pointer for HeapValue<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            HeapValue::Ref(ref_) => write!(f, "_{}", ref_.index),
            _ => write!(f, "{}", self),
        }
    }
}
