(* Tests for sml-egraph: hashcons dedup, union-find find/merge, congruence
   closure via rebuild, rewrite-rule application, equality saturation, and
   cost-based extraction. All reference values are hand-computed against a
   small fixed arithmetic term language (+, *, /, f, g and nullary symbols
   a, b, c, x, z, 0, 1, 2) -- see the "egg" paper (Willsey et al., POPL 2021)
   for the e-node/e-class/hashcons/congruence formulation being tested. *)

structure Tests =
struct
  open Harness
  structure EG = Egraph

  fun v s = EG.Node (s, [])
  fun bin op_ a b = EG.Node (op_, [a, b])

  fun runAll () =
    let
      (* ---------------------------------------------------------- *)
      val () = section "hashcons: structural dedup on add"
      val g0 = EG.empty ()
      val (g1, idA1) = EG.addTerm g0 (v "a")
      val (g2, idA2) = EG.addTerm g1 (v "a")
      val () = check "same nullary term dedups to same id" (idA1 = idA2)
      val () = checkInt "numClasses after 1 distinct term" (1, EG.numClasses g2)
      val (g3, _) = EG.addTerm g2 (v "0")
      val (g4, idPlus1) = EG.addTerm g3 (bin "+" (v "a") (v "0"))
      val (g5, idPlus2) = EG.addTerm g4 (bin "+" (v "a") (v "0"))
      val () = check "same compound term dedups to same id" (idPlus1 = idPlus2)
      val () = checkInt "numClasses: a, 0, (+ a 0)" (3, EG.numClasses g5)
      val () = checkInt "numNodes: one enode per class here" (3, EG.numNodes g5)
      val (g6, _) = EG.addTerm g5 (v "b")
      val (g7, idPlusB) = EG.addTerm g6 (bin "+" (v "a") (v "b"))
      val () = check "different compound term gets a new class" (idPlusB <> idPlus1)
      val () = checkInt "numClasses grows for distinct term" (5, EG.numClasses g7)

      (* ---------------------------------------------------------- *)
      val () = section "union-find: find / merge / equivalent"
      val u0 = EG.empty ()
      val (u1, idA) = EG.addTerm u0 (v "a")
      val (u2, idB) = EG.addTerm u1 (v "b")
      val (u3, idC) = EG.addTerm u2 (v "c")
      val () = check "distinct classes initially" (not (EG.equivalent u3 idA idB))
      val u4 = EG.merge u3 idA idB
      val () = check "find agrees after merge" (EG.find u4 idA = EG.find u4 idB)
      val () = check "equivalent true after merge" (EG.equivalent u4 idA idB)
      val () = check "unrelated class still distinct" (not (EG.equivalent u4 idA idC))
      val u5 = EG.merge u4 idA idB (* merge again: no-op *)
      val () = checkInt "re-merging already-equivalent classes is a no-op"
                 (EG.numClasses u4, EG.numClasses u5)
      val u6 = EG.merge u5 idB idC
      val () = check "transitivity: merging b,c also unifies a,c" (EG.equivalent u6 idA idC)
      val () = checkInt "numClasses collapses to 1" (1, EG.numClasses u6)

      (* ---------------------------------------------------------- *)
      val () = section "congruence: propagates through nested terms"
      val c0 = EG.empty ()
      val (c1, idFab) = EG.addTerm c0 (EG.Node ("f", [v "a", v "b"]))
      val (c2, idFac) = EG.addTerm c1 (EG.Node ("f", [v "a", v "c"]))
      val (c3, idGfabx) = EG.addTerm c2 (EG.Node ("g", [EG.Node ("f", [v "a", v "b"]), v "x"]))
      val (c4, idGfacx) = EG.addTerm c3 (EG.Node ("g", [EG.Node ("f", [v "a", v "c"]), v "x"]))
      val () = check "f(a,b) <> f(a,c) initially" (not (EG.equivalent c4 idFab idFac))
      val () = check "g(f(a,b),x) <> g(f(a,c),x) initially"
                 (not (EG.equivalent c4 idGfabx idGfacx))
      val (c5, idBb) = EG.addTerm c4 (v "b")
      val (c6, idCc) = EG.addTerm c5 (v "c")
      val c7 = EG.rebuild (EG.merge c6 idBb idCc)
      val () = check "b,c merged" (EG.equivalent c7 idBb idCc)
      val () = check "congruence level 1: f(a,b) = f(a,c)" (EG.equivalent c7 idFab idFac)
      val () = check "congruence level 2: g(f(a,b),x) = g(f(a,c),x)"
                 (EG.equivalent c7 idGfabx idGfacx)

      (* ---------------------------------------------------------- *)
      val () = section "rewrite: additive identity (+ ?x 0) -> ?x"
      val identityRule =
        { name = "add-zero", lhs = EG.PNode ("+", [EG.PVar "x", EG.PNode ("0", [])]),
          rhs = EG.PVar "x" }
      val d0 = EG.empty ()
      val (d1, idA') = EG.addTerm d0 (v "a")
      val (d2, idAPlus0) = EG.addTerm d1 (bin "+" (v "a") (v "0"))
      val () = check "a and (a+0) distinct before rule" (not (EG.equivalent d2 idA' idAPlus0))
      val (d3, changed1) = EG.applyRules [identityRule] d2
      val () = check "applying identity rule reports a change" changed1
      val () = check "a and (a+0) equivalent after rule" (EG.equivalent d3 idA' idAPlus0)

      (* ---------------------------------------------------------- *)
      val () = section "rewrite: commutativity (+ ?x ?y) -> (+ ?y ?x)"
      val commRule =
        { name = "add-comm", lhs = EG.PNode ("+", [EG.PVar "x", EG.PVar "y"]),
          rhs = EG.PNode ("+", [EG.PVar "y", EG.PVar "x"]) }
      val e0 = EG.empty ()
      val (e1, idAB) = EG.addTerm e0 (bin "+" (v "a") (v "b"))
      val (e2, idBA) = EG.addTerm e1 (bin "+" (v "b") (v "a"))
      val () = check "(a+b) and (b+a) distinct before rule" (not (EG.equivalent e2 idAB idBA))
      val (e3, changed2) = EG.applyRules [commRule] e2
      val () = check "applying commutativity reports a change" changed2
      val () = check "(a+b) and (b+a) equivalent after rule" (EG.equivalent e3 idAB idBA)

      (* ---------------------------------------------------------- *)
      val () = section "rewrite: multiplicative identity (* ?x 1) -> ?x"
      val mulOneRule =
        { name = "mul-one", lhs = EG.PNode ("*", [EG.PVar "x", EG.PNode ("1", [])]),
          rhs = EG.PVar "x" }
      val f0 = EG.empty ()
      val (f1, idA2) = EG.addTerm f0 (v "a")
      val (f2, idATimes1) = EG.addTerm f1 (EG.Node ("*", [v "a", v "1"]))
      val (f3, changed3) = EG.applyRules [mulOneRule] f2
      val () = check "applying mul-one reports a change" changed3
      val () = check "a and (a*1) equivalent after rule" (EG.equivalent f3 idA2 idATimes1)

      (* ---------------------------------------------------------- *)
      val () = section "rewrite: no match means no change"
      val h0 = EG.empty ()
      val (h1, _) = EG.addTerm h0 (v "a")
      val (h2, changed4) = EG.applyRules [mulOneRule] h1
      val () = check "no match => unchanged" (not changed4)
      val () = checkInt "numClasses stable when no rule matches" (1, EG.numClasses h2)

      (* ---------------------------------------------------------- *)
      val () = section "saturation: (a*2)/2 simplifies toward a"
      val cancelRule =
        { name = "mul-div-cancel",
          lhs = EG.PNode ("/", [EG.PNode ("*", [EG.PVar "x", EG.PVar "y"]), EG.PVar "y"]),
          rhs = EG.PVar "x" }
      val s0 = EG.empty ()
      val satTerm = EG.Node ("/", [EG.Node ("*", [v "a", v "2"]), v "2"])
      val (s1, idSatTerm) = EG.addTerm s0 satTerm
      val (s2, idSatA) = EG.addTerm s1 (v "a")
      val () = check "(a*2)/2 and a distinct before saturation"
                 (not (EG.equivalent s2 idSatTerm idSatA))
      val (s3, satIters) = EG.saturate [cancelRule] 10 s2
      val () = check "saturation used at least one pass" (satIters >= 1)
      val () = check "fixpoint reached before the iteration cap" (satIters < 10)
      val () = check "(a*2)/2 and a equivalent after saturation"
                 (EG.equivalent s3 idSatTerm idSatA)
      (* fresh graph: s2 above was already mutated in place by the saturate
         call that produced s3 (egraphs are mutable handles, not persistent
         snapshots -- see egraph.sig), so it cannot be reused to test a
         zero-iteration run against pre-saturation state. *)
      val s0' = EG.empty ()
      val (s1', idSatTerm') = EG.addTerm s0' satTerm
      val (s2', idSatA') = EG.addTerm s1' (v "a")
      val (s4, satIters0) = EG.saturate [cancelRule] 0 s2'
      val () = checkInt "maxIters=0 runs zero passes" (0, satIters0)
      val () = check "no change with zero passes"
                 (not (EG.equivalent s4 idSatTerm' idSatA'))

      (* ---------------------------------------------------------- *)
      val () = section "extraction: minimum-cost representative"
      val x0 = EG.empty ()
      val (x1, idXA) = EG.addTerm x0 (v "a")
      val (x2, _) = EG.addTerm x1 (v "0")
      val (x3, idXAPlus0) = EG.addTerm x2 (bin "+" (v "a") (v "0"))
      val x4 = EG.rebuild (EG.merge x3 idXA idXAPlus0)
      val () = check "a and (a+0) equivalent after merge" (EG.equivalent x4 idXA idXAPlus0)
      val unitCost = fn (_ : string) => 1
      val extracted1 = EG.extract unitCost x4 idXAPlus0
      val () = check "extract with unit cost picks the smaller representative 'a'"
                 (extracted1 = v "a")

      (* ---------------------------------------------------------- *)
      val () = section "extraction: custom cost function is honored"
      val y0 = EG.empty ()
      val (y1, idYA) = EG.addTerm y0 (v "a")
      val (y2, idYZ) = EG.addTerm y1 (v "z")
      val y3 = EG.rebuild (EG.merge y2 idYA idYZ)
      val costPreferZ = fn s => if s = "a" then 100 else 1
      val costPreferA = fn s => if s = "z" then 100 else 1
      val () = check "extract with costPreferZ picks z"
                 (EG.extract costPreferZ y3 idYA = v "z")
      val () = check "extract with costPreferA picks a"
                 (EG.extract costPreferA y3 idYA = v "a")

      (* ---------------------------------------------------------- *)
      val () = section "extraction: post-saturation picks the cheapest form"
      val z0 = EG.empty ()
      val zTerm = EG.Node ("/", [EG.Node ("*", [v "a", v "2"]), v "2"])
      val (z1, idZTerm) = EG.addTerm z0 zTerm
      val (z2, _) = EG.addTerm z1 (v "a")
      val (z3, _) = EG.saturate [cancelRule] 10 z2
      val () = check "extraction after saturation yields 'a'"
                 (EG.extract unitCost z3 idZTerm = v "a")

      (* ---------------------------------------------------------- *)
      val () = section "inspection: classes / classNodes"
      val w0 = EG.empty ()
      val (w1, idWA) = EG.addTerm w0 (v "a")
      val (w2, idWZero) = EG.addTerm w1 (v "0")
      val (w3, idWSum) = EG.addTerm w2 (bin "+" (v "a") (v "0"))
      val () = checkInt "classes has 3 entries" (3, length (EG.classes w3))
      val nodesOfSum = EG.classNodes w3 idWSum
      val () = check "classNodes of the sum class has exactly the + enode"
                 (nodesOfSum = [EG.ENode ("+", [EG.find w3 idWA, EG.find w3 idWZero])])

      (* ---------------------------------------------------------- *)
      val () = section "errors"
      val () = checkRaises "extract on a class id never added raises NoExtraction"
                 (fn () => EG.extract (fn _ => 1) (EG.empty ()) 999)
      val badRule =
        { name = "bad", lhs = EG.PNode ("f", [EG.PVar "x"]), rhs = EG.PVar "y" }
      val bg0 = EG.empty ()
      val (bg1, _) = EG.addTerm bg0 (EG.Node ("f", [v "a"]))
      val () = checkRaises "rhs referencing an unbound pattern var raises UnboundPatternVar"
                 (fn () => EG.applyRules [badRule] bg1)

      (* ---------------------------------------------------------- *)
      val () = section "errors: a bad rule leaves the graph unchanged"
      fun unbound rules g =
        (ignore (EG.applyRules rules g); "none") handle EG.UnboundPatternVar s => s
      val partialRule =
        { name = "partial", lhs = EG.PNode ("f", [EG.PVar "x"]),
          rhs = EG.PNode ("g", [EG.PNode ("h", [EG.PVar "x"]), EG.PVar "y"]) }
      val (bg2, _) = EG.addTerm (EG.empty ()) (EG.Node ("f", [v "a"]))
      val () = checkString "names the unbound variable" ("y", unbound [partialRule] bg2)
      val () = checkInt "no stray classes" (2, EG.numClasses bg2)
      val () = checkInt "no stray e-nodes" (2, EG.numNodes bg2)
      val wrapRule =
        { name = "wrap", lhs = EG.PNode ("f", [EG.PVar "x"]),
          rhs = EG.PNode ("k", [EG.PVar "x"]) }
      val () = checkString "checked before an earlier good rule is applied"
                 ("y", unbound [wrapRule, badRule] bg2)
      val () = checkInt "good rule not applied either" (2, EG.numClasses bg2)

      (* ---------------------------------------------------------- *)
      val () = section "errors: ids never allocated are rejected"
      fun invalid f = (ignore (f ()); "none") handle EG.InvalidId i => Int.toString i
      val ig = EG.empty ()
      val () = checkString "merge on an empty graph" ("0", invalid (fn () => EG.merge ig 0 1))
      val () = checkInt "rejected merge creates no class" (0, EG.numClasses ig)
      val (_, ia) = EG.addTerm ig (v "a")
      val (_, ib) = EG.addTerm ig (v "b")
      val () = check "later classes stay distinct" (not (EG.equivalent ig ia ib))
      val () = checkString "merge: second id" ("2", invalid (fn () => EG.merge ig ia 2))
      val () = checkString "find" ("~1", invalid (fn () => EG.find ig ~1))
      val () = checkString "classNodes" ("2", invalid (fn () => EG.classNodes ig 2))
      val () = checkString "addEnode child"
                 ("7", invalid (fn () => EG.addEnode ig (EG.ENode ("f", [ia, 7]))))
      val () = checkString "last allocated id is accepted" ("none", invalid (fn () => EG.find ig 1))

      (* ---------------------------------------------------------- *)
      val () = section "extraction: large and negative costs"
      (* d1 = +(x,x), d2 = +(d1,d1), ... d15: 65535 nodes as a term, so the
         cost 65535 * 40000 = 2621400000 is past a 32-bit int. *)
      val dg = EG.empty ()
      fun double (0, i) = i
        | double (n, i) = double (n - 1, #2 (EG.addEnode dg (EG.ENode ("+", [i, i]))))
      val top = double (15, #2 (EG.addTerm dg (v "x")))
      fun termSize (EG.Node (_, ts)) = List.foldl (fn (t, n) => n + termSize t) 1 ts
      val () = checkInt "cost beyond 32 bits does not overflow"
                 (65535, termSize (EG.extract (fn _ => 40000) dg top))
      (* {a, f(a)} in one class: f wraps around to its own class *)
      val ng = EG.empty ()
      val (_, na) = EG.addTerm ng (v "a")
      val (_, nf) = EG.addTerm ng (EG.Node ("f", [v "a"]))
      val chain = EG.extract (fn s => if s = "f" then ~1 else 0) ng nf
      val () = check "negative cost without a cycle still extracts"
                 (chain = EG.Node ("f", [v "a"]))
      val _ = EG.rebuild (EG.merge ng na nf)
      (* the call budget turns a runaway relaxation into a failed check *)
      val calls = ref 0
      fun budget cost s =
        (calls := !calls + 1; if !calls > 10000 then raise Fail "runaway" else cost s)
      val () = check "negative cycle raises NegativeCycle"
                 ((ignore (EG.extract (budget (fn s => if s = "f" then ~1 else 0)) ng na); false)
                  handle EG.NegativeCycle => true | Fail _ => false)
      val () = check "zero-cost cycle extracts the finite term"
                 (EG.extract (fn _ => 0) ng na = v "a")
    in
      Harness.run ()
    end

  val run = runAll
end
