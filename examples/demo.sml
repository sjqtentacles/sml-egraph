(* demo.sml - a walkthrough of hashcons dedup, congruence closure, rewrite
   rules, equality saturation, and cost-based extraction. Deterministic:
   identical output on every run and both compilers. *)

structure EG = Egraph

fun v s = EG.Node (s, [])
fun bin op_ a b = EG.Node (op_, [a, b])

fun termToString (EG.Node (op_, [])) = op_
  | termToString (EG.Node (op_, args)) =
      "(" ^ op_ ^ " " ^ String.concatWith " " (List.map termToString args) ^ ")"

fun boolToYesNo true = "yes" | boolToYesNo false = "no"

(* ---- 1. hashcons dedup ------------------------------------------------ *)
val () = print "1. Hashcons dedup: adding (+ a 0) twice\n"
val g0 = EG.empty ()
val (g1, idAPlus0First) = EG.addTerm g0 (bin "+" (v "a") (v "0"))
val (g2, idAPlus0Second) = EG.addTerm g1 (bin "+" (v "a") (v "0"))
val () = print ("   same id both times: " ^ boolToYesNo (idAPlus0First = idAPlus0Second) ^ "\n")
val () = print ("   e-classes so far: " ^ Int.toString (EG.numClasses g2) ^
                " (a, 0, (+ a 0))\n")

(* ---- 2. congruence closure --------------------------------------------- *)
val () = print "\n2. Congruence: f(a,b) and f(a,c) merge once b = c\n"
val (g3, idFab) = EG.addTerm g2 (EG.Node ("f", [v "a", v "b"]))
val (g4, idFac) = EG.addTerm g3 (EG.Node ("f", [v "a", v "c"]))
val () = print ("   f(a,b) = f(a,c) before merging b,c? " ^
                boolToYesNo (EG.equivalent g4 idFab idFac) ^ "\n")
val (g5, idB) = EG.addTerm g4 (v "b")
val (g6, idC) = EG.addTerm g5 (v "c")
val g7 = EG.rebuild (EG.merge g6 idB idC)
val () = print ("   f(a,b) = f(a,c) after merging b,c?  " ^
                boolToYesNo (EG.equivalent g7 idFab idFac) ^ "\n")

(* ---- 3. rewrite rules --------------------------------------------------- *)
val () = print "\n3. Rewrite rules: (+ ?x 0) -> ?x and (+ ?x ?y) -> (+ ?y ?x)\n"
val identityRule =
  { name = "add-zero", lhs = EG.PNode ("+", [EG.PVar "x", EG.PNode ("0", [])]),
    rhs = EG.PVar "x" }
val commRule =
  { name = "add-comm", lhs = EG.PNode ("+", [EG.PVar "x", EG.PVar "y"]),
    rhs = EG.PNode ("+", [EG.PVar "y", EG.PVar "x"]) }
val (g8, idA) = EG.addTerm g7 (v "a")
val (g9, changed) = EG.applyRules [identityRule, commRule] g8
val () = print ("   a = (+ a 0) after one pass? " ^
                boolToYesNo (EG.equivalent g9 idA idAPlus0First) ^
                " (changed: " ^ boolToYesNo changed ^ ")\n")

(* ---- 4. equality saturation --------------------------------------------- *)
val () = print "\n4. Saturation: (a * 2) / 2  ->  a\n"
val cancelRule =
  { name = "mul-div-cancel",
    lhs = EG.PNode ("/", [EG.PNode ("*", [EG.PVar "x", EG.PVar "y"]), EG.PVar "y"]),
    rhs = EG.PVar "x" }
val s0 = EG.empty ()
val satTerm = EG.Node ("/", [EG.Node ("*", [v "a", v "2"]), v "2"])
val (s1, idSatTerm) = EG.addTerm s0 satTerm
val (s2, idSatA) = EG.addTerm s1 (v "a")
val (s3, iters) = EG.saturate [cancelRule] 10 s2
val () = print ("   starting term: " ^ termToString satTerm ^ "\n")
val () = print ("   passes to fixpoint: " ^ Int.toString iters ^ "\n")
val () = print ("   equivalent to 'a' after saturation? " ^
                boolToYesNo (EG.equivalent s3 idSatTerm idSatA) ^ "\n")

(* ---- 5. extraction -------------------------------------------------------- *)
val () = print "\n5. Extraction: minimum-cost representative of a class\n"
val unitCost = fn (_ : string) => 1
val extractedSat = EG.extract unitCost s3 idSatTerm
val () = print ("   extract (a*2)/2's class, unit cost => " ^ termToString extractedSat ^ "\n")
val extractedAdd = EG.extract unitCost g9 idAPlus0First
val () = print ("   extract (+ a 0)'s class, unit cost => " ^ termToString extractedAdd ^ "\n")
val (z0, idZ) = EG.addTerm g9 (v "z")
val z1 = EG.rebuild (EG.merge z0 idA idZ)
val preferZ = fn s => if s = "a" then 100 else 1
val preferA = fn s => if s = "z" then 100 else 1
val () = print ("   same class {a,z}, cost prefers 'a' expensive => " ^
                termToString (EG.extract preferZ z1 idA) ^ "\n")
val () = print ("   same class {a,z}, cost prefers 'z' expensive => " ^
                termToString (EG.extract preferA z1 idA) ^ "\n")
