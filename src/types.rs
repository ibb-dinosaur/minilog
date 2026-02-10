use std::fmt::Display;
use std::collections::HashMap;

use crate::heap::{HeapValue, Gc};

/// Functor identifies a predicate or compound term by name and arity
#[derive(Debug, Hash, Eq, PartialEq)]
pub struct Functor {
    pub name: String,
    pub arity: usize,
}

/// Represents a Prolog term (used in clauses and queries)
#[derive(Debug)]
pub enum PrologTerm {
    Int(i64),
    /// A variable (e.g., X, Y, _123)
    Var(String),
    /// A compound term with functor name and arguments (e.g., f(a, b))
    /// An atom is represented as Compound with empty args
    Compound(String, Vec<PrologTerm>),
}

impl Display for PrologTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PrologTerm::Var(name) => write!(f, "{}", name),
            PrologTerm::Compound(name, args) => {
                write!(f, "{}", name)?;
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
            }
            PrologTerm::Int(n) => write!(f, "{}", n),
        }
    }
}

impl PrologTerm {
    /// Resolve variables in the term using the given variable bindings
    pub fn solve<'gc>(&self, vars: &HashMap<String, Gc<'gc, HeapValue<'gc>>>) -> Self {
        match self {
            PrologTerm::Var(name) => {
                if let Some(val) = vars.get(name) {
                    HeapValue::to_term(*val)
                } else {
                    PrologTerm::Var(name.clone())
                }
            }
            PrologTerm::Compound(name, args) => {
                let solved_args = args.iter().map(|arg| arg.solve(vars)).collect();
                PrologTerm::Compound(name.clone(), solved_args)
            }
            PrologTerm::Int(n) => PrologTerm::Int(*n),
        }
    }

    pub fn convert_to_expr(self) -> Option<PrologExpr> {
        match self {
            PrologTerm::Var(name) => Some(PrologExpr::Var(name.clone())),
            PrologTerm::Compound(name, args) => {
                Some(PrologExpr::Predicate(name.clone(), args))
            }
            PrologTerm::Int(_) => None,
        }
    }
}

/// Top-level expression (used in query goals and clause bodies)
#[derive(Debug)]
pub enum PrologExpr {
    /// A variable expression
    Var(String),
    /// A predicate call with arguments
    Predicate(String, Vec<PrologTerm>),
}

impl Display for PrologExpr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PrologExpr::Var(name) => write!(f, "{}", name),
            PrologExpr::Predicate(name, args) => {
                write!(f, "{}", name)?;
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
            }
        }
    }
}

#[derive(Debug)]
pub enum ClauseBody {
    Expr(PrologExpr),
    Cut,
}

/// A Prolog clause (fact or rule)
#[derive(Debug)]
pub struct Clause {
    /// Arguments in the head of the clause
    pub head_args: Vec<PrologTerm>,
    /// Conjunction of expressions in the body (empty for facts)
    pub body: Vec<ClauseBody>,
    pub has_cut: bool,
}

impl Display for Clause {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "(")?;
        for (i, arg) in self.head_args.iter().enumerate() {
            write!(f, "{}", arg)?;
            if i < self.head_args.len() - 1 {
                write!(f, ", ")?;
            }
        }
        write!(f, ")")?;
        if !self.body.is_empty() {
            write!(f, " :- ")?;
            for (i, expr) in self.body.iter().enumerate() {
                match expr {
                    ClauseBody::Cut => write!(f, "!")?,
                    ClauseBody::Expr(e) => write!(f, "{}", e)?,
                }
                if i < self.body.len() - 1 {
                    write!(f, ", ")?;
                }
            }
        }
        Ok(())
    }
}

/// A predicate definition with all its clauses
#[derive(Debug)]
pub struct PredicateDefinition {
    pub name: String,
    pub arity: usize,
    pub clauses: Vec<Clause>,
}

impl Display for PredicateDefinition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for clause in &self.clauses {
            write!(f, "{}", self.name)?;
            write!(f, "{}", clause)?;
            writeln!(f, ".")?;
        }
        Ok(())
    }       
}

/// A complete Prolog program
#[derive(Debug)]
pub struct Program {
    pub predicates: Vec<PredicateDefinition>,
}

impl Display for Program {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for pred in &self.predicates {
            write!(f, "{}", pred)?;
        }
        Ok(())
    }
}
