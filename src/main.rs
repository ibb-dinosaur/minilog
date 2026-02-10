mod parser;
mod heap;
mod vm;
mod types;

use types::{PrologExpr, PrologTerm, Program};
use vm::VM;

/// Entry point for the Prolog interpreter
fn main() {
    // builtin predicates
    let builtin = vec![
        // `=`(X, X).
        types::PredicateDefinition {
            name: "=".to_string(),
            arity: 2,
            clauses: vec![
                types::Clause {
                    head_args: vec![
                        PrologTerm::Var("X".to_string()),
                        PrologTerm::Var("X".to_string()),
                    ],
                    body: vec![],
                    has_cut: false,
                },
            ],
        },
        // \=(X, Y) :- X = Y, !, fail.
        // \=(_, _).
        types::PredicateDefinition {
            name: "\\=".to_string(),
            arity: 2,
            clauses: vec![
                types::Clause {
                    head_args: vec![
                        PrologTerm::Var("X".to_string()),
                        PrologTerm::Var("Y".to_string()),
                    ],
                    body: vec![
                        types::ClauseBody::Expr(PrologExpr::Predicate(
                            "=".to_string(),
                            vec![
                                PrologTerm::Var("X".to_string()),
                                PrologTerm::Var("Y".to_string()),
                            ],
                        )),
                        types::ClauseBody::Cut,
                        types::ClauseBody::Expr(PrologExpr::Predicate(
                            "fail".to_string(),
                            vec![],
                        )),
                    ],
                    has_cut: true,
                },
                types::Clause {
                    head_args: vec![
                        PrologTerm::Var("_".to_string()),
                        PrologTerm::Var("_".to_string()),
                    ],
                    body: vec![],
                    has_cut: false,
                },
            ],
        },
    ];

    // Sample Prolog program
    /*let test = "
    %child(john, mary).
    %child(mary, susan).
    %grandchild(david, john).
    %grandparent(X, Y) :- child(X, Z), child(Z, Y).
    %grandparent(X, Y) :- grandchild(Y, X).

    top(Res) :- nreverse([1,2,3,4,5,6,7,8,9,10,11,12,
		      13,14,15,16,17,18,19,20,21,
		      22,23,24,25,26,27,28,29,30],Res).
    nreverse([X|L0],L) :- nreverse(L0,L1), concatenate(L1,[X],L).
    nreverse([],[]).
    concatenate([X|L1],L2,[X|L3]) :- concatenate(L1,L2,L3).
    concatenate([],L,L).
    ";*/
    /*let test2 = "
top(X) :- zebra(X).

zebra(Houses) :-
	houses(Houses),
	my_member(house(red, english, _, _, _), Houses),
	my_member(house(_, spanish, dog, _, _), Houses),
	my_member(house(green, _, _, coffee, _), Houses),
	my_member(house(_, ukrainian, _, tea, _), Houses),
	right_of(house(green,_,_,_,_), house(ivory,_,_,_,_), Houses),
	my_member(house(_, _, snails, _, winstons), Houses),
	my_member(house(yellow, _, _, _, kools), Houses),
	Houses = [_, _, house(_, _, _, milk, _), _,_],
	Houses = [house(_, norwegian, _, _, _)|_],
	next_to(house(_,_,_,_,chesterfields), house(_,_,fox,_,_), Houses),
	next_to(house(_,_,_,_,kools), house(_,_,horse,_,_), Houses),
	my_member(house(_, _, _, orange_juice, lucky_strikes), Houses),
	my_member(house(_, japanese, _, _, parliaments), Houses),
	next_to(house(_,norwegian,_,_,_), house(blue,_,_,_,_), Houses),
	my_member(house(_, _, zebra, _, _), Houses),
	my_member(house(_, _, _, water, _), Houses).

houses([
	house(_, _, _, _, _),
	house(_, _, _, _, _),
	house(_, _, _, _, _),
	house(_, _, _, _, _),
	house(_, _, _, _, _)
]).

right_of(A, B, [B, A | _]).
right_of(A, B, [_ | Y]) :- right_of(A, B, Y).

next_to(A, B, [A, B | _]).
next_to(A, B, [B, A | _]).
next_to(A, B, [_ | Y]) :- next_to(A, B, Y).

my_member(X, [X|_]).
my_member(X, [_|Y]) :- my_member(X, Y).
    ";*/
    let test3 = "
% Facts defining available colors
color(red).
color(green).
color(blue).
% Predicate with a red cut: commits to the first color found
favorite_color(C) :- color(C), !.
    ";
    
    // Parse the program
    let mut prog = parser::parse_prolog(test3).unwrap();
    prog.predicates.extend(builtin);
    
    // Create a query: grandparent(john, Y)?
    let q = PrologExpr::Predicate(
        "favorite_color".to_string(),
        vec![
            PrologTerm::Var("Res".to_string()),
        ],
    );

    // Leak program to get 'static lifetime required by VM
    let prog_static: &'static Program = Box::leak(Box::new(prog));

    // Create GC arena with VM
    let mut gc: gc_arena::Arena<vm::S> = gc_arena::Arena::new(|_mc| VM::new(prog_static, false));

    // Time query
    let start = std::time::Instant::now();
    // Evaluate query
    match vm::toplevel_eval(&mut gc, &q) {
        Ok(res) => println!("{}", res),
        Err(_) => println!("Query failed"),
    }
    match vm::toplevel_find_next_solution(&mut gc, &q) {
        Ok(res) => println!("{}", res),
        Err(_) => println!("Query failed"),
    }
    let duration = start.elapsed();
    println!("Query took: {:?}", duration);
}
