(* egraph.sml - e-graph with union-find, hashcons, congruence closure
   (full-table fixpoint rebuild), pattern-matching equality saturation, and
   Bellman-Ford-style minimum-cost extraction.

   Internal representation uses small association lists (linear scan) for
   the union-find parent map, the per-class raw e-node lists, and the
   hashcons table. This keeps the implementation simple and, crucially,
   deterministic across MLton and Poly/ML: there is no hashing and no
   reliance on the default `Word`/`int` width, only structural `=` on
   strings and int lists and list order that is a pure function of
   insertion order. Fine for the modest e-graphs this library targets;
   a production e-graph would back these with real hash tables. *)

structure Egraph :> EGRAPH =
struct
  type id = int

  datatype term = Node of string * term list
  datatype enode = ENode of string * id list
  datatype pat = PVar of string | PNode of string * pat list

  type rule = { name : string, lhs : pat, rhs : pat }

  exception UnboundPatternVar of string
  exception NoExtraction
  exception NegativeCycle
  exception InvalidId of id

  type egraph =
    { parent   : (id * id) list ref,       (* non-root ids only *)
      nodesOf  : (id * enode list) list ref, (* root id -> raw e-nodes *)
      hashcons : (enode * id) list ref,      (* canonical e-node -> id *)
      nextId   : id ref,
      dirty    : id list ref }

  fun empty () : egraph =
    { parent = ref [], nodesOf = ref [], hashcons = ref [], nextId = ref 0, dirty = ref [] }

  fun alFind eq k xs =
    case List.find (fn (k', _) => eq (k', k)) xs of
      SOME (_, v) => SOME v
    | NONE => NONE

  fun alRemove eq k xs = List.filter (fn (k', _) => not (eq (k', k))) xs

  (* ---------------------------------------------------------------- *)
  (* Ids are allocated densely from 0, so any id outside [0, nextId) was
     never handed out by this graph. Accepting one would let it collide
     with a class allocated later. *)
  fun checkId (g : egraph) (x : id) : unit =
    if x < 0 orelse x >= !(#nextId g) then raise InvalidId x else ()

  fun find (g : egraph) (x : id) : id =
    let
      fun go x =
        case alFind (op =) x (!(#parent g)) of
          NONE => x
        | SOME p => if p = x then x else go p
    in checkId g x; go x end

  fun equivalent g a b = find g a = find g b

  fun canonicalize g (ENode (op_, args)) = ENode (op_, List.map (find g) args)

  fun classNodesRaw g cid =
    case alFind (op =) cid (!(#nodesOf g)) of SOME ns => ns | NONE => []

  fun nub xs =
    List.foldr (fn (x, acc) => if List.exists (fn y => y = x) acc then acc else x :: acc) [] xs

  fun classNodes g cid =
    let val r = find g cid
    in nub (List.map (canonicalize g) (classNodesRaw g r)) end

  fun classes (g : egraph) : id list =
    nub (List.map (fn (cid, _) => find g cid) (!(#nodesOf g)))

  fun numClasses g = length (classes g)

  fun numNodes (g : egraph) : int =
    List.foldl (fn ((_, ns), acc) => acc + length ns) 0 (!(#nodesOf g))

  (* ---------------------------------------------------------------- *)
  fun newId (g : egraph) : id =
    let val i = !(#nextId g) in (#nextId g) := i + 1; i end

  (* Raw union of the classes of two ids, no congruence repair. Returns the
     resulting root id. Marks the new root dirty for a later `rebuild`. *)
  fun union (g : egraph) (a : id) (b : id) : id =
    let val ra = find g a and rb = find g b
    in
      if ra = rb then ra
      else
        let
          val (winner, loser) = if ra < rb then (ra, rb) else (rb, ra)
          val loserNodes = classNodesRaw g loser
          val winnerNodes = classNodesRaw g winner
        in
          (#parent g) := (loser, winner) :: alRemove (op =) loser (!(#parent g));
          (#nodesOf g) :=
            (winner, winnerNodes @ loserNodes)
            :: alRemove (op =) winner (alRemove (op =) loser (!(#nodesOf g)));
          (#dirty g) := winner :: !(#dirty g);
          winner
        end
    end

  fun merge g a b = (ignore (union g a b); g)

  (* Insert a canonical e-node into the hashcons table under a fresh class,
     recording its raw node list. Does NOT check for an existing entry --
     callers must do the hashcons lookup first. *)
  fun addFresh (g : egraph) (enode : enode) : id =
    let val i = newId g
    in
      (#nodesOf g) := (i, [enode]) :: !(#nodesOf g);
      (#hashcons g) := (enode, i) :: !(#hashcons g);
      i
    end

  fun addEnodeId (g : egraph) (ENode (op_, args)) : id =
    let
      val cargs = List.map (find g) args
      val key = ENode (op_, cargs)
    in
      case alFind (op =) key (!(#hashcons g)) of
        SOME existing => find g existing
      | NONE => addFresh g key
    end

  fun addEnode g enode = (g, addEnodeId g enode)

  fun addTermId (g : egraph) (Node (op_, children)) : id =
    let val cids = List.map (addTermId g) children
    in addEnodeId g (ENode (op_, cids)) end

  fun addTerm g t = (g, addTermId g t)

  (* ---------------------------------------------------------------- *)
  (* Restore the congruence invariant to a fixpoint. A merge of class X can
     make some *other* class's e-node canonicalize to a form that now
     collides with another class in the hashcons table (e.g. merging b,c
     makes f(a,b) and f(a,c) collide) -- the class doing the colliding is
     not X itself, so tracking only "classes touched by a union" as dirty
     (as opposed to all classes referencing them) is not enough. Instead,
     each round canonicalizes and re-hashconses *every* current class; a
     round that triggers no new union is a fixpoint (re-scanning again
     could not discover anything new, since the union-find state, and
     hence every canonical form, would be unchanged). This is simpler than
     the incremental worklist-over-parents algorithm and, since e-graphs
     here are small, cheap enough; it always terminates because a round
     that keeps looping must merge at least one pair of classes, and the
     number of classes is finite and strictly decreases each such round. *)
  fun rebuild (g : egraph) : egraph =
    let
      fun oneRound () : bool =
        let
          val changed = ref false
          val roots = classes g
          val () =
            List.app
              (fn c0 =>
                let
                  val c = find g c0
                  val raw = classNodesRaw g c
                  val canon = nub (List.map (canonicalize g) raw)
                  val () =
                    (#nodesOf g) := (c, canon) :: alRemove (op =) c (!(#nodesOf g))
                  val () =
                    List.app
                      (fn n =>
                        case alFind (op =) n (!(#hashcons g)) of
                          NONE => (#hashcons g) := (n, c) :: !(#hashcons g)
                        | SOME existing =>
                            let val ec = find g existing and cc = find g c
                            in
                              if ec <> cc
                              then (ignore (union g ec cc); changed := true)
                              else if existing <> cc
                              then
                                (#hashcons g) :=
                                  (n, cc) :: alRemove (op =) n (!(#hashcons g))
                              else ()
                            end)
                      canon
                in () end)
              roots
        in !changed end
      fun loop () = if oneRound () then loop () else ()
    in (#dirty g) := []; loop (); g end

  (* ---------------------------------------------------------------- *)
  (* Pattern matching: matchPat g pat cid returns one substitution (a list
     of (var, id) pairs) per way `pat` matches some e-node in class `cid`. *)
  fun combine (s1 : (string * id) list) (s2 : (string * id) list) : (string * id) list option =
    let
      fun ok () =
        List.all
          (fn (k, v) =>
            case alFind (op =) k s2 of
              NONE => true
            | SOME v2 => v = v2)
          s1
    in
      if ok ()
      then SOME (s1 @ List.filter (fn (k, _) => not (List.exists (fn (k2, _) => k2 = k) s1)) s2)
      else NONE
    end

  fun matchPat (g : egraph) (PVar v) (cid : id) : (string * id) list list = [[(v, find g cid)]]
    | matchPat g (PNode (op_, pargs)) cid =
        let
          val nodes = classNodesRaw g (find g cid)
          val candidates =
            List.filter
              (fn ENode (o_, args) => o_ = op_ andalso length args = length pargs)
              nodes
        in
          List.concat (List.map (fn ENode (_, args) => matchArgs g pargs args) candidates)
        end

  and matchArgs g [] [] = [[]]
    | matchArgs g (p :: ps) (a :: rest) =
        let
          val subsHere = matchPat g p a
          val subsRest = matchArgs g ps rest
        in
          List.concat
            (List.map (fn s1 => List.mapPartial (fn s2 => combine s1 s2) subsRest) subsHere)
        end
    | matchArgs _ _ _ = []

  fun lookupVar (subst : (string * id) list) v =
    case alFind (op =) v subst of
      SOME id => id
    | NONE => raise UnboundPatternVar v

  fun instantiate (g : egraph) (subst : (string * id) list) (PVar v) : id = lookupVar subst v
    | instantiate g subst (PNode (op_, pargs)) =
        addEnodeId g (ENode (op_, List.map (instantiate g subst) pargs))

  fun allRootsOf (g : egraph) = classes g

  fun patVars (PVar v) = [v]
    | patVars (PNode (_, ps)) = List.concat (List.map patVars ps)

  (* Every rhs variable must be bound by the lhs. Checked before a pass
     touches the graph, so a bad rule never leaves it half-updated. *)
  fun checkRule ({ lhs, rhs, ... } : rule) : unit =
    let val bound = patVars lhs
    in
      List.app
        (fn v =>
          if List.exists (fn b => b = v) bound then () else raise UnboundPatternVar v)
        (patVars rhs)
    end

  fun applyRules (rules : rule list) (g : egraph) : egraph * bool =
    let
      val () = List.app checkRule rules
      val roots = allRootsOf g
      val matches =
        List.concat
          (List.map
            (fn r =>
              List.concat
                (List.map (fn c => List.map (fn s => (r, c, s)) (matchPat g (#lhs r) c)) roots))
            rules)
      (* Materialize every rhs instantiation before applying any merges, so a
         pass never observes the effects of its own merges. *)
      val toMerge =
        List.map (fn (r, c, s) => (c, instantiate g s (#rhs r))) matches
      val changed = ref false
      val () =
        List.app
          (fn (c, rhsId) =>
            if find g c <> find g rhsId
            then (ignore (union g c rhsId); changed := true)
            else ())
          toMerge
      val g' = rebuild g
    in (g', !changed) end

  fun saturate (rules : rule list) (maxIters : int) (g : egraph) : egraph * int =
    let
      fun loop g n =
        if n >= maxIters then (g, n)
        else
          let val (g', changed) = applyRules rules g
          in if changed then loop g' (n + 1) else (g', n) end
    in loop g 0 end

  (* ---------------------------------------------------------------- *)
  (* Minimum-cost extraction: Bellman-Ford-style relaxation to fixpoint.
     costs : root id -> (best cost so far, best e-node witnessing it).
     Costs are summed over the extracted term, whose size can be exponential
     in the number of classes, so they are kept in IntInf. *)
  fun extract (costFn : string -> int) (g : egraph) (rootId : id) : term =
    let
      val costs : (id * (IntInf.int * enode)) list ref = ref []
      fun getCost cid = alFind (op =) cid (!costs)

      fun nodeCost (ENode (op_, args)) : IntInf.int option =
        let val childCosts = List.map (fn a => getCost (find g a)) args
        in
          if List.exists (fn NONE => true | _ => false) childCosts
          then NONE
          else
            SOME
              (List.foldl
                 (fn (SOME (c, _), acc) => c + acc | (NONE, _) => raise Fail "impossible")
                 (IntInf.fromInt (costFn op_))
                 childCosts)
        end

      fun roundOnce () : bool =
        let
          val changed = ref false
          val () =
            List.app
              (fn r =>
                let
                  val nodes = classNodesRaw g r
                  val best =
                    List.foldl
                      (fn (n, acc) =>
                        case nodeCost n of
                          NONE => acc
                        | SOME c =>
                            (case acc of
                               NONE => SOME (c, n)
                             | SOME (c0, _) => if c < c0 then SOME (c, n) else acc))
                      NONE
                      nodes
                in
                  case best of
                    NONE => ()
                  | SOME (c, n) =>
                      (case getCost r of
                         SOME (c0, _) =>
                           if c < c0
                           then (costs := (r, (c, n)) :: alRemove (op =) r (!costs); changed := true)
                           else ()
                       | NONE => (costs := (r, (c, n)) :: !costs; changed := true))
                end)
              (classes g)
        in !changed end

      (* A minimum-cost term never needs to repeat a class along a path, so
         its height is at most the number of classes and that many rounds
         suffice. An improvement after that can only come from a cycle of
         classes whose total cost is negative, which has no minimum. *)
      fun fixpt left =
        if not (roundOnce ()) then ()
        else if left = 0 then raise NegativeCycle
        else fixpt (left - 1)

      fun checkRoot () = checkId g rootId handle InvalidId _ => raise NoExtraction

      fun build cid =
        case getCost (find g cid) of
          NONE => raise NoExtraction
        | SOME (_, ENode (op_, args)) => Node (op_, List.map build args)
    in checkRoot (); fixpt (numClasses g); build rootId end
end
