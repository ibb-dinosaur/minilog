use crate::types::{Clause, ClauseBody, PredicateDefinition, Program, PrologExpr, PrologTerm};

use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq)]
enum Token {
    Atom(String),
    Var(String),
    Int(i64),
    LParen,
    RParen,
    LBracket,
    RBracket,
    /// |
    Bar,
    /// = (the binary predicate of unification)
    Equal,
    /// ! (cut operator)
    ExclMark,
    Comma,
    ColonDash,
    Dot,
}

fn tokenize(input: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let mut chars = input.chars().peekable();
    while chars.peek().is_some() {
        let ch = *chars.peek().unwrap();
        if ch.is_whitespace() {
            chars.next();
            continue;
        }
        if ch == '%' {
            // Skip comment to end of line
            while let Some(c) = chars.next() {
                if c == '\n' {
                    break;
                }
            }
            continue;
        }
        if ch.is_alphabetic() || ch == '_' {
            let mut s = String::new();
            while let Some(&c) = chars.peek() {
                if c.is_alphanumeric() || c == '_' {
                    s.push(c);
                    chars.next();
                } else {
                    break;
                }
            }
            if s.chars().next().unwrap().is_uppercase() || s.starts_with('_') {
                tokens.push(Token::Var(s));
            } else {
                tokens.push(Token::Atom(s));
            }
        } else if ch.is_ascii_digit() {
            let mut s = String::new();
            while let Some(&c) = chars.peek() {
                if c.is_ascii_digit() {
                    s.push(c);
                    chars.next();
                } else {
                    break;
                }
            }
            tokens.push(Token::Int(s.parse().unwrap()));
        } else if ch == '(' {
            tokens.push(Token::LParen);
            chars.next();
        } else if ch == ')' {
            tokens.push(Token::RParen);
            chars.next();
        } else if ch == ',' {
            tokens.push(Token::Comma);
            chars.next();
        } else if ch == '.' {
            tokens.push(Token::Dot);
            chars.next();
        } else if ch == '[' {
            tokens.push(Token::LBracket);
            chars.next();
        } else if ch == ']' {
            tokens.push(Token::RBracket);
            chars.next();
        } else if ch == '|' {
            tokens.push(Token::Bar);
            chars.next();
        } else if ch == '=' {
            tokens.push(Token::Equal);
            chars.next();
        } else if ch == '!' {
            tokens.push(Token::ExclMark);
            chars.next();
        } else if ch == ':' {
            chars.next();
            if chars.peek() == Some(&'-') {
                tokens.push(Token::ColonDash);
                chars.next();
            } else {
                return Err(format!("Invalid character after ':'"));
            }
        } else {
            return Err(format!("Invalid character: {}", ch));
        }
    }
    Ok(tokens)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Parser { tokens, pos: 0 }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.tokens.len()
    }

    fn peek(&self) -> Result<&Token, String> {
        if self.is_eof() {
            Err("Unexpected EOF".to_string())
        } else {
            Ok(&self.tokens[self.pos])
        }
    }

    fn next(&mut self) -> Result<Token, String> {
        let token = self.peek()?.clone();
        self.pos += 1;
        Ok(token)
    }

    fn consume(&mut self, expected: Token) -> Result<(), String> {
        let token = self.next()?;
        if token == expected {
            Ok(())
        } else {
            Err(format!("Expected {:?}, got {:?}", expected, token))
        }
    }

    fn parse_term(&mut self) -> Result<PrologTerm, String> {
        let token = self.next()?;
        match token {
            Token::Atom(s) => {
                if let Ok(Token::LParen) = self.peek().cloned() {
                    self.next()?;
                    let mut args = Vec::new();
                    if self.peek()? != &Token::RParen {
                        args.push(self.parse_term()?);
                        while self.peek()? == &Token::Comma {
                            self.next()?;
                            args.push(self.parse_term()?);
                        }
                    }
                    self.consume(Token::RParen)?;
                    Ok(PrologTerm::Compound(s, args))
                } else {
                    Ok(PrologTerm::Compound(s, Vec::new()))
                }
            }
            Token::Var(s) => Ok(PrologTerm::Var(s)),
            Token::Int(n) => Ok(PrologTerm::Int(n)),
            Token::LBracket => {
                self.parse_list()
            },
            _ => Err(format!("Invalid term start: {:?}", token)),
        }
    }

    fn parse_list(&mut self) -> Result<PrologTerm, String> {
        // assumes LBracket was eaten
        if self.peek()? == &Token::RBracket {
            self.next()?;
            // `[]` (nil) atom
            return Ok(PrologTerm::Compound("[]".to_string(), Vec::new()));
        }
        let mut elements = Vec::new();
        let mut tail = PrologTerm::Compound("[]".to_string(), Vec::new()); // default tail is nil
        loop {
            elements.push(self.parse_term()?);
            if self.peek()? == &Token::Comma {
                self.next()?;
            } else if self.peek()? == &Token::Bar {
                self.next()?;
                tail = self.parse_term()?;
                break;
            } else {
                break;
            }
        }
        self.consume(Token::RBracket)?;
        // build up using the `[|]` functor as cons
        for elem in elements.into_iter().rev() {
            tail = PrologTerm::Compound("[|]".to_string(), vec![elem, tail]);
        }
        Ok(tail)
    }

    fn parse_expr(&mut self) -> Result<PrologExpr, String> {
        let left = self.parse_term()?;
        if self.peek() == Ok(&Token::Equal) {
            self.next()?;
            let right = self.parse_term()?;
            // represent unification as a predicate call to `=`
            Ok(PrologExpr::Predicate("=".to_string(), vec![left, right]))
        } else {
            match left.convert_to_expr() {
                Some(expr) => Ok(expr),
                None => Err("Invalid expression".to_string()),
            }
        }
    }

    fn parse_clause(&mut self) -> Result<(String, Clause), String> {
        let head_term = self.parse_term()?;
        let (name, head_args) = match head_term {
            PrologTerm::Compound(n, a) => (n, a),
            _ => return Err("Head must be atom or compound term".to_string()),
        };
        let mut body = Vec::new();
        let mut has_cut = false;
        if self.peek()? == &Token::ColonDash {
            self.next()?;
            loop {
                if self.peek()? == &Token::ExclMark {
                    self.next()?;
                    body.push(ClauseBody::Cut);
                    has_cut = true;
                } else {
                    body.push(ClauseBody::Expr(self.parse_expr()?));
                }
                if self.peek()? == &Token::Comma {
                    self.next()?;
                } else {
                    break;
                }
            }
        }
        self.consume(Token::Dot)?;
        Ok((name, Clause { head_args, body, has_cut }))
    }

    fn parse_program(&mut self) -> Result<Program, String> {
        let mut map: HashMap<(String, usize), Vec<Clause>> = HashMap::new();
        while !self.is_eof() {
            let (name, clause) = self.parse_clause()?;
            let arity = clause.head_args.len();
            map.entry((name, arity)).or_insert_with(Vec::new).push(clause);
        }
        let mut predicates = Vec::new();
        for ((name, arity), clauses) in map {
            predicates.push(PredicateDefinition { name, arity, clauses });
        }
        // Sort predicates alphabetically by name for consistent order, optional
        predicates.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(Program { predicates })
    }
}

pub fn parse_prolog(input: &str) -> Result<Program, String> {
    let tokens = tokenize(input)?;
    let mut parser = Parser::new(tokens);
    parser.parse_program()
}