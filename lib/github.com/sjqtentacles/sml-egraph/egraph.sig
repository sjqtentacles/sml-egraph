(* egraph.sig

   An e-graph (equivalence graph): a data structure for compactly
   representing many equivalent versions of expression terms and applying
   rewrite rules to all of them simultaneously ("equality saturation").

   Terminology follows "egg: Fast and Extensible Equality Saturation"
   (Willsey, Nandi, Wang, Flatt, Tatlock, Panchekha; POPL 2021):
     - an *e-node* is a symbol/operator applied to a list of e-class ids;
     - an *e-class* is a set of e-nodes known to be equivalent, identified by
       an id;
     - a *hashcons* table maps canonical e-nodes to their e-class id, giving
       structural deduplication;
     - the *congruence invariant*: if two e-nodes have the same operator and
       their children are pairwise equivalent (same e-class after `find`),
       the two e-nodes' e-classes must themselves be equivalent. `rebuild`
       restores this invariant to a fixpoint after a batch of merges
       (a full-table congruence-closure pass rather than the incremental
       worklist of the egg paper -- documented scope cut for simplicity;
       it produces the same congruence-closed result).

   Purity: no FFI, threads, wall-clock, or randomness. The egraph type is
   implemented with internal mutable state (arrays/refs) for a tractable
   union-find and hashcons, but every operation is a deterministic function
   of its arguments -- same inputs always produce the same outputs, and the
   same sequence of operations produces byte-identical results under MLton
   and Poly/ML. Functions that "update" an egraph mutate it in place and
   return it, so callers thread it through `let val (g, id) = addTerm g t`
   exactly as they would a persistent structure. Unlike a persistent
   structure, though, an egraph is a single mutable handle: unlike e.g.
   sml-fenwick's trees, an earlier `val g0 = ...` binding is NOT an
   independent snapshot once further operations have mutated it -- it
   refers to the same underlying state as any later binding derived from
   it. Keep a value around only for its id/name results, not to "go back"
   to an earlier state. *)

signature EGRAPH =
sig
  type id = int

  (* A ground term over an operator/symbol applied to sub-terms. Used to
     build initial e-graph content and to read back extracted results.
     Nullary Node ("a", []) represents both variables and constants -- the
     term language does not distinguish them. *)
  datatype term = Node of string * term list

  (* An e-node: an operator applied to a list of e-class ids (its children).
     Equality is structural (op name + child id list), which is what the
     hashcons table dedups on. *)
  datatype enode = ENode of string * id list

  (* A pattern used in a rewrite rule. PVar binds any e-class under a name;
     the same name used twice in one pattern must bind to the *same* class
     for the match to succeed. PNode matches a specific operator applied to
     sub-patterns (arity must match exactly). *)
  datatype pat = PVar of string | PNode of string * pat list

  type rule = { name : string, lhs : pat, rhs : pat }

  type egraph

  val empty : unit -> egraph

  (* Raised with the offending id by `find`, `equivalent`, `canonicalize`,
     `addEnode`, `merge` and `classNodes` when given an id this graph never
     allocated. The graph is left unchanged. *)
  exception InvalidId of id

  (* ---- core: union-find, hashcons, congruence ---- *)

  (* Canonical representative id of the e-class containing `id` (no path
     compression, but a fresh call always returns the current root). *)
  val find : egraph -> id -> id

  val equivalent : egraph -> id -> id -> bool

  (* Replace every child id in an e-node with its current `find` root. *)
  val canonicalize : egraph -> enode -> enode

  (* Add a single e-node. If a structurally-equal (post-canonicalization)
     e-node already exists (hashcons hit), returns its existing class id;
     otherwise allocates a fresh class. *)
  val addEnode : egraph -> enode -> egraph * id

  (* Add a whole ground term, recursively adding/deduplicating sub-terms. *)
  val addTerm : egraph -> term -> egraph * id

  (* Union the e-classes of two ids (no-op if already equivalent). Marks
     both as needing repair; call `rebuild` to restore the congruence
     invariant (propagating any further merges this union implies). *)
  val merge : egraph -> id -> id -> egraph

  (* Restore the congruence invariant to a fixpoint: repeatedly canonicalize
     every stored e-node, and whenever two distinct classes hashcons to the
     same canonical e-node, merge them, until no more merges are triggered.
     Always terminates (each merge strictly reduces the number of classes). *)
  val rebuild : egraph -> egraph

  (* ---- inspection ---- *)

  val classes    : egraph -> id list          (* current distinct class roots *)
  val classNodes : egraph -> id -> enode list (* canonicalized, deduped e-nodes of a class *)
  val numClasses : egraph -> int
  val numNodes   : egraph -> int              (* total e-nodes summed over all classes *)

  (* ---- equality saturation ---- *)

  (* One saturation pass: match every rule's lhs against every current
     class, add the instantiated rhs for every match found (all matches are
     read before any are applied, so a pass never observes its own
     mid-pass merges), union each match's class with its rhs instantiation,
     then rebuild. Returns whether any merge happened. *)
  val applyRules : rule list -> egraph -> egraph * bool

  (* Repeat applyRules until a pass makes no change (fixpoint) or maxIters
     passes have run, whichever comes first. Returns the final egraph and
     the number of passes actually executed. *)
  val saturate : rule list -> int -> egraph -> egraph * int

  (* A rule's rhs uses a variable its lhs does not bind. `applyRules` checks
     every rule, whether or not it matches, before changing the graph. *)
  exception UnboundPatternVar of string

  (* extract costFn g id -- extract the minimum-cost representative term of
     the e-class containing `id`. Cost of a node = costFn op + sum of its
     children's extracted costs (a simple Bellman-Ford-style relaxation to
     fixpoint; well-defined whenever every reachable class has at least one
     finite-cost e-node, e.g. always true if some nullary e-node is
     reachable in every cycle of e-classes). Costs are summed in IntInf, so
     they cannot overflow. NoExtraction is raised when the class has no
     finite term or `id` was never allocated. Negative costs are allowed,
     but if some cycle of e-classes in the graph has negative total cost
     there is no minimum and NegativeCycle is raised. *)
  exception NoExtraction
  exception NegativeCycle
  val extract : (string -> int) -> egraph -> id -> term
end
