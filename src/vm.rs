use std::collections::{HashMap, HashSet};
use std::cell::RefCell;

use gc_arena::{Collect, Gc, Mutation};

use crate::heap::{HeapValue, Ref};
use crate::types::{Clause, ClauseBody, Functor, PredicateDefinition, Program, PrologExpr, PrologTerm};

thread_local! {
    /// Thread-local storage for interned functors
    static FUNCTORS: RefCell<HashSet<&'static Functor>> = RefCell::new(HashSet::new());
}

/// Get or create a static functor with the given name and arity
fn get_functor(name: String, arity: usize) -> &'static Functor {
    FUNCTORS.with(|functors| {
        let mut set = functors.borrow_mut();
        // Check if functor already exists
        let ftor = Functor { name, arity };
        if set.contains(&ftor) {
            set.get(&ftor).unwrap()
        } else {
            let ftor_ref = &*Box::leak(Box::new(ftor));
            set.insert(ftor_ref);
            ftor_ref
        }
    })
}

/// Convert a PrologTerm to a heap-allocated value
/// Allocates variables in the provided HashMap
pub fn write_term<'gc>(
    term: &PrologTerm,
    mc: &Mutation<'gc>,
    vars: &mut HashMap<String, Gc<'gc, HeapValue<'gc>>>,
) -> Gc<'gc, HeapValue<'gc>> {
    match term {
        PrologTerm::Var(name) => {
            // Reuse existing variable or create new reference
            if let Some(&var) = vars.get(name) {
                var
            } else {
                let r = Gc::new(mc, HeapValue::Ref(Ref::new()));
                // special case: don't save `_`
                if name != "_" {
                    vars.insert(name.clone(), r);
                }
                r
            }
        }
        PrologTerm::Compound(name, args) => {
            let ftor = get_functor(name.clone(), args.len());
            let arg_vals: Vec<_> = args.iter().map(|a| write_term(a, mc, vars)).collect();
            Gc::new(mc, HeapValue::Term(ftor, arg_vals.into_boxed_slice()))
        }
        PrologTerm::Int(n) => Gc::new(mc, HeapValue::PrimInt(*n)),
    }
}

/// Unify two heap values
/// Returns true if unification succeeded, false otherwise
/// Bindings are added to the trail for backtracking
fn unify<'gc>(
    mut a: Gc<'gc, HeapValue<'gc>>,
    mut b: Gc<'gc, HeapValue<'gc>>,
    trail: &mut Vec<Gc<'gc, HeapValue<'gc>>>,
    mc: &Mutation<'gc>,
) -> bool {
    // Dereference both values
    a = HeapValue::deref(a);
    b = HeapValue::deref(b);

    // Check if they're the same pointer
    if Gc::ptr_eq(a, b) {
        return true;
    }

    match (&*a, &*b) {
        (HeapValue::Ref(r1), HeapValue::Ref(r2)) => {
            // Both are unbound vars
            // Bind newer ref to older ref
            if r2.index < r1.index {
                HeapValue::ref_resolve_to(a, b, mc);
                trail.push(a);
            } else {
                HeapValue::ref_resolve_to(b, a, mc);
                trail.push(b);
            }
            true
        }
        // One is a reference, bind it to the term
        (HeapValue::Ref(_), _) => {
            HeapValue::ref_resolve_to(a, b, mc);
            trail.push(a);
            true
        }
        (_, HeapValue::Ref(_)) => {
            HeapValue::ref_resolve_to(b, a, mc);
            trail.push(b);
            true
        }
        // Both are terms - unify structurally
        (HeapValue::Term(f1, args1), HeapValue::Term(f2, args2)) => {
            // Functors must match
            if f1.name != f2.name || f1.arity != f2.arity {
                return false;
            }
            // Unify all arguments
            for (a1, a2) in args1.iter().zip(args2.iter()) {
                if !unify(*a1, *a2, trail, mc) {
                    return false;
                }
            }
            true
        }
        (HeapValue::PrimInt(n1), HeapValue::PrimInt(n2)) => n1 == n2,
        (_, _) => false, // Mismatched types can't unify
    }
}

/// Outcome of a single VM step
#[derive(Debug)]
pub enum StepOutcome {
    /// Entered a new clause
    EnteredClause,
    /// Returned from a predicate call
    ReturnedFromPredicate,
    /// Query succeeded at top level
    TopLevelSuccess,
}

/// Failure mode for a VM step
#[derive(Debug)]
pub enum StepFailure {
    /// Backtrack to choice point
    FailBacktrack,
    /// Complete failure (no more choice points)
    TopLevelFailure,
}

pub type StepResult = Result<StepOutcome, StepFailure>;

/// Current execution frame (one per active clause)
#[derive(Clone, Copy)]
struct Frame<'prog, 'gc> {
    /// The clause being executed
    clause: &'prog Clause,
    /// Local variables for this clause
    vars: Option<Gc<'gc, gc_arena::lock::RefLock<HashMap<String, Gc<'gc, HeapValue<'gc>>>>>>,
    /// Index of next body expression to execute
    next_body: u32,
    /// Saved choice point (B register) at time of entry of the predicate
    /// Required to implement cut (!)
    /// Only saved if the clause contains a cut in its body
    saved_b: Option<Gc<'gc, ChoicePoint<'prog, 'gc>>>,
}

unsafe impl Collect for Frame<'_, '_> {
    fn needs_trace() -> bool { true }
    fn trace(&self, cc: &gc_arena::Collection) {
        self.vars.trace(cc);
    }
}

/// Continuation point for returning from predicate calls
struct Cont<'prog, 'gc> {
    /// Frame to return to
    frame: Frame<'prog, 'gc>,
    /// Previous continuation point
    prev_cp: Option<Gc<'gc, Cont<'prog, 'gc>>>,
}

unsafe impl Collect for Cont<'_, '_> {
    fn needs_trace() -> bool { true }
    fn trace(&self, cc: &gc_arena::Collection) {
        self.frame.trace(cc);
        self.prev_cp.trace(cc);
    }
}

/// Choice point for backtracking
struct ChoicePoint<'prog, 'gc> {
    /// Predicate being tried
    pred: &'prog PredicateDefinition,
    /// Index of next clause to try
    next_clause_index: usize,
    /// Arguments to the predicate call
    saved_pred_args: Gc<'gc, Vec<Gc<'gc, HeapValue<'gc>>>>,
    /// Saved continuation point
    saved_cp: Option<Gc<'gc, Cont<'prog, 'gc>>>,
    /// Saved choice point
    saved_b: Option<Gc<'gc, ChoicePoint<'prog, 'gc>>>,
    /// Bottom of trail at this choice point
    trail_bottom: usize,
}

unsafe impl Collect for ChoicePoint<'_, '_> {
    fn needs_trace() -> bool { true }
    fn trace(&self, cc: &gc_arena::Collection) {
        // `self.pred` doesn't reference the heap
        self.saved_pred_args.trace(cc);
        self.saved_cp.trace(cc);
        self.saved_b.trace(cc);
    }
}

/// The Prolog virtual machine
pub struct VM<'prog, 'gc> {
    /// The program being executed
    prog: &'prog Program,
    /// Current execution frame (P register)
    p: Option<Frame<'prog, 'gc>>,
    /// Current continuation point (CP register)
    cp: Option<Gc<'gc, Cont<'prog, 'gc>>>,
    /// Current choice point (B register)
    b: Option<Gc<'gc, ChoicePoint<'prog, 'gc>>>,
    /// Trail stack for backtracking variable bindings
    trail_stack: Vec<Gc<'gc, HeapValue<'gc>>>,
    /// Top-level query variables (for result extraction)
    pub toplevel_vars: HashMap<String, Gc<'gc, HeapValue<'gc>>>,
    /// Tracing mode. If true, print every time a new predicate is entered.
    pub trace: bool,
}

unsafe impl Collect for VM<'_, '_> {
    fn needs_trace() -> bool { true }
    fn trace(&self, cc: &gc_arena::Collection) {
        // `self.prog` doesn't reference the heap
        self.p.trace(cc);
        self.cp.trace(cc);
        self.b.trace(cc);
        self.trail_stack.trace(cc);
        self.toplevel_vars.trace(cc);
    }
}

impl<'prog, 'gc> VM<'prog, 'gc> {
    /// Create a new VM for the given program
    pub fn new(prog: &'prog Program, trace: bool) -> Self {
        VM {
            prog,
            p: None,
            cp: None,
            b: None,
            trail_stack: Vec::new(),
            toplevel_vars: HashMap::new(),
            trace,
        }
    }

    /// Enter a specific clause of a predicate
    /// Creates a choice point if there are alternative clauses
    fn enter_clause(
        &mut self,
        pred: &'prog PredicateDefinition,
        clause_index: usize,
        args: &[Gc<'gc, HeapValue<'gc>>],
        mc: &Mutation<'gc>,
    ) -> StepResult {
        let clause = &pred.clauses[clause_index];
        
        // Create choice point if there are more clauses to try
        if clause_index + 1 < pred.clauses.len() {
            let cp = ChoicePoint {
                pred,
                next_clause_index: clause_index + 1,
                saved_pred_args: Gc::new(mc, args.to_vec()),
                saved_cp: self.cp,
                saved_b: self.b.take(),
                trail_bottom: self.trail_stack.len(),
            };
            self.b = Some(Gc::new(mc, cp));
        }

        // Unify arguments with clause head
        let mut clause_vars = HashMap::new();
        for (param, arg) in clause.head_args.iter().zip(args.iter()) {
            let param_val = write_term(param, mc, &mut clause_vars);
            if !unify(param_val, *arg, &mut self.trail_stack, mc) {
                // Unification failed
                if self.trace {
                    println!("fail");
                }
                return Err(StepFailure::FailBacktrack);
            }
        }

        // Create new frame
        let vars_gc = if clause_vars.is_empty() {
            None
        } else {
            Some(Gc::new(mc, gc_arena::lock::RefLock::new(clause_vars)))
        };
        
        self.p = Some(Frame {
            clause,
            vars: vars_gc,
            next_body: 0,
            saved_b: if clause.has_cut { self.b } else { None }
        });

        Ok(StepOutcome::EnteredClause)
    }

    /// Enter a predicate by name and arguments
    /// Finds the matching predicate and enters its first clause
    fn enter_predicate(
        &mut self,
        pname: &str,
        args: &[Gc<'gc, HeapValue<'gc>>],
        mc: &Mutation<'gc>,
    ) -> StepResult {
        // log if tracing enabled
        if self.trace {
            print!("entering {}(", pname);
            for (i, arg) in args.iter().enumerate() {
                print!("{}", arg);
                if i < args.len() - 1 {
                    print!(", ");
                }
            }
            println!(")");
        }

        // special case
        if pname == "fail" && args.len() == 0 {
            return Err(StepFailure::FailBacktrack);
        }

        match self
            .prog
            .predicates
            .iter()
            .find(|pred| pred.name == pname && pred.arity == args.len())
        {
            Some(pred) => self.enter_clause(pred, 0, args, mc),
            None => {
                // Predicate doesn't exist - fail
                if self.trace {
                    println!("fail");
                }
                Err(StepFailure::FailBacktrack)
            }
        }
    }

    /// Evaluate the next expression in the current clause body
    pub fn eval_next_expr_in_rule(&mut self, mc: &Mutation<'gc>) -> StepResult {
        let mut frame = self.p.take().unwrap();
        
        // Check if we've finished all body expressions
        if frame.next_body as usize >= frame.clause.body.len() {
            self.p = Some(frame);
            return self.return_from_predicate_success();
        }

        let expr = &frame.clause.body[frame.next_body as usize];
        match expr {
            ClauseBody::Cut => {
                // A cut discards all choice points created since the unification
                // of the current clause's head.
                self.b = frame.saved_b;
                // continue to next expr
                frame.next_body += 1;
                self.p = Some(frame);
                self.eval_next_expr_in_rule(mc)
            }
            ClauseBody::Expr(PrologExpr::Predicate(pname, args)) => {
                let mut arg_vals = Vec::new();
                
                // Get or create variable environment
                match frame.vars {
                    Some(vars_gc) => {
                        let mut vars = Gc::unlock(vars_gc, mc).borrow_mut();
                        for arg in args {
                            let val = write_term(arg, mc, &mut *vars);
                            arg_vals.push(val);
                        }
                    }
                    None => {
                        let mut vars = HashMap::new();
                        for arg in args {
                            let val = write_term(arg, mc, &mut vars);
                            arg_vals.push(val);
                        }
                        if !vars.is_empty() {
                            frame.vars = Some(Gc::new(mc, gc_arena::lock::RefLock::new(vars)));
                        }
                    }
                }
                
                frame.next_body += 1;
                
                // Create return continuation before entering predicate
                let ret_c = Cont {
                    frame,
                    prev_cp: self.cp,
                };
                self.cp = Some(Gc::new(mc, ret_c));
                
                self.enter_predicate(pname, &arg_vals, mc)
            }
            ClauseBody::Expr(PrologExpr::Var(var)) => {
                // standalone variables (`:- X`) are treated as invocations of call (`:- call(X)`)
                let var_gc = frame.vars.map(|vars| 
                    vars.borrow().get(var).map(|x| *x)).flatten().expect("Unbound variable in body");
                // Variable must already be bound to something
                match &*HeapValue::deref(var_gc) {
                    HeapValue::PrimInt(_) => panic!("Cannot `call` an integer"),
                    HeapValue::Ref(_) => panic!("Cannot `call` an unbound variable"),
                    HeapValue::Term(pname, args) => {
                        frame.next_body += 1;
                        // Create return continuation before entering predicate
                        let ret_c = Cont {
                            frame,
                            prev_cp: self.cp,
                        };
                        self.cp = Some(Gc::new(mc, ret_c));
                        self.enter_predicate(&pname.name, args, mc)
                    },
                }
            }
            _ => panic!("Only predicate expressions are supported in body"),
        }
    }

    /// Return from a successful predicate call
    fn return_from_predicate_success(&mut self) -> StepResult {
        match self.cp.take() {
            Some(cont) => {
                self.p = Some(cont.frame);
                self.cp = cont.prev_cp;
                if self.trace {
                    println!("success");
                }
                Ok(StepOutcome::ReturnedFromPredicate)
            }
            None => {
                // No continuation - top-level success
                if self.trace {
                    println!("success");
                }
                Ok(StepOutcome::TopLevelSuccess)
            }
        }
    }

    /// Backtrack to the most recent choice point
    /// Returns the predicate, clause index, and arguments for the next attempt
    fn backtrack(
        &mut self,
        mc: &Mutation<'gc>,
    ) -> Option<(&'prog PredicateDefinition, usize, Gc<'gc, Vec<Gc<'gc, HeapValue<'gc>>>>)> {
        let choicepoint = self.b.take()?;

        // Rewind trail to undo variable bindings
        for val in self.trail_stack.drain(choicepoint.trail_bottom..) {
            HeapValue::ref_rewind(val, mc);
        }

        // Restore saved state
        self.b = choicepoint.saved_b;
        self.cp = choicepoint.saved_cp;

        // Try next clause
        if choicepoint.next_clause_index >= choicepoint.pred.clauses.len() {
            // No more clauses - backtrack again
            return self.backtrack(mc);
        }

        Some((
            choicepoint.pred,
            choicepoint.next_clause_index,
            choicepoint.saved_pred_args,
        ))
    }

    /// Backtrack and enter the next clause
    fn backtrack_and_enter(&mut self, mc: &Mutation<'gc>) -> StepResult {
        match self.backtrack(mc) {
            None => Err(StepFailure::TopLevelFailure),
            Some((pred, clause_index, args)) => {
                match self.enter_clause(pred, clause_index, &args, mc) {
                    Ok(res) => Ok(res),
                    Err(_) => self.backtrack_and_enter(mc),
                }
            }
        }
    }

    /// Debug print VM state
    #[allow(dead_code)]
    pub fn dbg(&self) {
        println!("VM STATE:");
        if let Some(p) = &self.p {
            println!("Current clause = {}", p.clause);
            if let Some(vars) = &p.vars {
                print!("Clause vars = [");
                for (k, v) in vars.borrow().iter() {
                    print!("{} -> {}, ", k, v);
                }
                println!("]");
            }
            println!("Next body index: {}", p.next_body);
        }
        if let Some(cp) = &self.cp {
            println!("Continuation frame");
            println!("  clause = {}", cp.frame.clause);
            println!("  next body index = {}", cp.frame.next_body);
        }
        if let Some(b) = &self.b {
            println!("Backtrack frame");
            println!("  predicate = {}/{}", b.pred.name, b.pred.arity);
            println!("  next clause = {}", b.pred.clauses[b.next_clause_index]);
            print!("  trail = [");
            for val in &self.trail_stack[b.trail_bottom..] {
                print!("{:p}, ", **val);
            }
            println!("]");
        }
    }
}

/// Rootable type for gc_arena
pub struct S;

impl<'a> gc_arena::Rootable<'a> for S {
    type Root = VM<'static, 'a>;
}

/// wrapper around gc_arena::mutate_root
fn vm_run_in_gc<R, F>(arena: &mut gc_arena::Arena<S>, f: F) -> R
where F: for<'gc> FnOnce(&'gc Mutation<'gc>, &'gc mut VM<'static, 'gc>) -> R {
    let result = arena.mutate_root(|mc, vm| f(mc, vm));
    /*if vm.collection_phase() != gc_arena::CollectionPhase::Sleeping {
        println!("{:?}", vm.collection_phase());
    }*/
    const COLLECTOR_GRANULARITY: f64 = 1024.0;
    if arena.metrics().allocation_debt() > COLLECTOR_GRANULARITY {
        if arena.collection_phase() == gc_arena::CollectionPhase::Collecting {
            arena.collect_debt();
        } else {
            if let Some(_marked) = arena.mark_debt() {
                /*marked.finalize(|fc, root| {
                    root.finalizers.prepare(fc);
                });
                self.arena.mark_all().unwrap().finalize(|fc, root| {
                    root.finalizers.finalize(fc);
                });*/
                // Immediately transition to `CollectionPhase::Sweeping`.
                arena.mark_all().unwrap().start_collecting();
            }
        }
    }
    result
}

/// Evaluate a top-level query
pub fn toplevel_eval(vm: &mut gc_arena::Arena<S>, query: &PrologExpr) -> Result<PrologExpr, ()> {
    let (pred, args) = match query {
        PrologExpr::Predicate(name, args) => (name, args),
        _ => panic!("Only predicate queries are supported at top-level"),
    };
    // Initialize query with fresh variables
    let res0 = vm_run_in_gc(vm, |mc, vm| {
        let mut arg_vals = Vec::new();
        let mut vars = HashMap::new();
        for arg in args {
            let val = write_term(arg, mc, &mut vars);
            arg_vals.push(val);
        }
        vm.toplevel_vars = vars;
        vm.enter_predicate(pred, &arg_vals, mc)
    });
    // Determine initial state
    match res0 {
        Err(StepFailure::FailBacktrack) => return Err(()), // fail
        Ok(StepOutcome::TopLevelSuccess) => return Ok(extract_solution(vm, query)), // success
        _ => {}, // continue
    };
    run_vm_until_result(vm, query)
}

pub fn toplevel_find_next_solution(vm: &mut gc_arena::Arena<S>, query: &PrologExpr) -> Result<PrologExpr, ()> {
    // simulate failure by backtracking to find the next solution
    let state = vm_run_in_gc(vm, |mc, vm| {
         match vm.backtrack_and_enter(mc) {
            Err(StepFailure::TopLevelFailure) => 0,
            Ok(StepOutcome::TopLevelSuccess) => 2,
            Ok(_) => 1,
            Err(_) => unreachable!(),
        }
    });
    match state {
        0 => Err(()), // failure
        2 => Ok(extract_solution(vm, query)), // success
        _ => run_vm_until_result(vm, query), // continue
    }
}

fn run_vm_until_result(vm: &mut gc_arena::Arena<S>, query: &PrologExpr) -> Result<PrologExpr, ()> {
    let mut state = 1; // 0 = fail, 1 = continue, 2 = success
    // Execute until success or failure
    loop {
        match state {
            0 => return Err(()), // failure
            2 => return Ok(extract_solution(vm, query)), // success
            _ => {}              // continue
        }

        state = vm_run_in_gc(vm, |mc, vm| {
            match vm.eval_next_expr_in_rule(mc) {
                Ok(StepOutcome::TopLevelSuccess) => 2,
                Ok(_) => 1, // continue evaluation
                Err(StepFailure::TopLevelFailure) => 0,
                Err(StepFailure::FailBacktrack) => {
                    match vm.backtrack_and_enter(mc) {
                        Err(StepFailure::TopLevelFailure) => 0,
                        Ok(StepOutcome::TopLevelSuccess) => 2,
                        Ok(_) => 1,
                        Err(_) => unreachable!(),
                    }
                }
            }
        })
    }
}

fn extract_solution(vm: &mut gc_arena::Arena<S>, query: &PrologExpr) -> PrologExpr {
    let (pred, args) = match query {
        PrologExpr::Predicate(name, args) => (name, args),
        _ => panic!("Only predicate queries are supported at top-level"),
    };
    // Extract solved query result
    let args_solved: Vec<PrologTerm> = vm_run_in_gc(vm, |_mc, vm| {
        args.iter()
            .map(|a| a.solve(&vm.toplevel_vars))
            .collect()
    });
    PrologExpr::Predicate(pred.to_string(), args_solved)
}