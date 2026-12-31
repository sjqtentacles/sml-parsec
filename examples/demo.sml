(* demo.sml - parses fixed literal strings with CharParsec's combinators: a
   function-call-style argument list, a `let name = <expr>` binding whose
   expression is built via CharExpr's precedence-table parser, a deliberately
   malformed expression to show error reporting (one line, then drawn against
   the source with errorPretty), and a declaration lexed with a TokenParserFn
   instance. Deterministic: identical output on every run and both
   compilers. *)

structure CP = CharParsec

infix 1 >>= >>
infix 1 <*
infix 4 <*> <$>
infixr 1 <|>
infix 0 <?>

open CP

val () = print "sml-parsec demo\n"
val () = print "================\n\n"

(* -- an identifier followed by a parenthesised, comma-separated argument list -- *)
val ident = identifier Char.isAlpha (fn c => Char.isAlpha c orelse Char.isDigit c)
val call  = ident >>= (fn name =>
            parens (commaSep integer) >>= (fn args =>
            return (name, args)))

val () =
    case parse call "sum(1, 2, 3, 42)" of
        Ok (name, args) =>
          print ("call:   " ^ name ^ "(...) parsed -> name=\"" ^ name ^ "\", args=["
                 ^ String.concatWith ", " (List.map Int.toString args) ^ "]\n")
      | Err e => print ("call:   " ^ errorToString e ^ "\n")

(* -- a `let name = <expr>` binding; the expression is an arithmetic grammar
      built from a precedence table with CharExpr.buildExpressionParser -- *)
local
  open CharExpr
  fun mulop () = lexeme (char #"*") >> return (op * )
  fun divop () = lexeme (char #"/") >> return (op div)
  fun addop () = lexeme (char #"+") >> return (op +)
  fun subop () = lexeme (char #"-") >> return (op -)
  fun table () =
      [ [ Infix (mulop (), LeftAssoc), Infix (divop (), LeftAssoc) ],
        [ Infix (addop (), LeftAssoc), Infix (subop (), LeftAssoc) ] ]
  fun factor () = lexeme integer <|> parens (delay exprP)
  and exprP () = buildExpressionParser (table ()) (delay factor)
in
  val arithExpr = delay exprP
end

val binding = keyword "let" >> ident >>= (fn name =>
              symbol "=" >> arithExpr >>= (fn v =>
              return (name, v)))

val () =
    case parse binding "let total = 2 + 3 * (4 - 1)" of
        Ok (name, v) => print ("let:    " ^ name ^ " = " ^ Int.toString v ^ "\n")
      | Err e => print ("let:    " ^ errorToString e ^ "\n")

(* -- a deliberately malformed expression, reported with a source position -- *)
val () =
    case parse arithExpr "2 + * 3" of
        Ok v => print ("bad:    unexpectedly succeeded with " ^ Int.toString v ^ "\n")
      | Err e => print ("bad:    " ^ errorToString e ^ "\n")

(* -- the same error drawn against the line it came from -- *)
val () =
    let val source = "2 + * 3"
    in case parse arithExpr source of
           Ok _ => ()
         | Err e => print ("\n" ^ errorPretty { file = SOME "demo.txt", source = source } e
                           ^ "\n\n")
    end

(* -- a lexer generated from a language description: every token skips the
      comments after it, `val` is a reserved word, and the string literal's
      escapes are decoded -- *)
structure Lang = TokenParserFn
  (val def = { lineComment = "--",
               blockComment = SOME ("{-", "-}"),
               nestedComments = true,
               identStart = Char.isAlpha,
               identLetter = Char.isAlphaNum,
               reserved = ["val"],
               opLetter = fn c => c = #"=",
               reservedOps = ["="],
               caseSensitive = true })

val decl = Lang.reserved "val" >> Lang.identifier >>= (fn name =>
           Lang.reservedOp "=" >> Lang.stringLiteral >>= (fn text =>
           return (name, text)))

val () =
    case runParser (Lang.whiteSpace >> (decl <* eof))
                   "{- greeting -} val msg = \"hi\\tthere\" -- done" of
        Ok (name, text) =>
          print ("tokens: " ^ name ^ " = \"" ^ String.toString text ^ "\" ("
                 ^ Int.toString (String.size text) ^ " characters)\n")
      | Err e => print ("tokens: " ^ errorToString e ^ "\n")
