-- Prove2me | Definitions.hex_e0.hex_4e.Def_graph_minor_core
-- name    : graph_minor_core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T10:50:57.582079+00:00
-- url     : https://prove2.me/theorems/e04ecc04-fa1f-5f31-80bb-f35084c27b14
-- title:
--   Graph minor theory core: minor-closed classes, excluded-minor characterizations, finite-support classes, the minor-minimal excluded list, K5/K3,3, and the topological layer
-- statement:
--   # Definition bundle `graph_minor_core` — the class layer of graph minor theory
--
--   **Source** (verbatim, Lovász, *Graph minor theory*, Bull. Amer. Math. Soc. 43 (2006), 75–86):
--
--   > "A monumental project in graph theory was recently completed. The project, started by
--   > Robertson and Seymour, and later joined by Thomas, led to entirely new concepts and a
--   > new way of looking at graph theory. The motivating problem was Kuratowski's
--   > characterization of planar graphs, and a far-reaching generalization of this,
--   > conjectured by Wagner: If a class of graphs is minor-closed (i.e., it is closed under
--   > deleting and contracting edges), then it can be characterized by a finite number of
--   > excluded minors."
--
--   > "Yet another formulation of this result is that in every infinite set $\{G_1, G_2, \dots\}$
--   > of finite graphs there are two graphs such that one is a minor of the other."
--
--   > "For every minor-closed class K there is a unique minimal list of excluded minors
--   > characterizing it: this consists of those graphs not in K for which every proper minor
--   > is in K. Theorem 4 asserts that the set of minor-minimal graphs not in K is finite."
--
--   All definitions live in namespace `LovaszGM` with `set_option autoImplicit false`, on top
--   of the platform's published branch-set minor definition
--   `RobertsonSeymour1986.GM5.IsMinor` (id `75f53c97-0329-4a22-a64c-79c8afa4d925`; Robertson–
--   Seymour, *Graph Minors. V*, JCTB 41 (1986), Sect. 1, p. 92: "A graph is a *minor* of
--   another if the first can be obtained by contraction from a subgraph of the second";
--   formalized as: pairwise disjoint nonempty vertex sets $\beta w$ inducing connected
--   subgraphs, one per vertex $w$ of the minor, with every edge of the minor realized by an
--   edge of the host between the corresponding branch sets).
--
--   ## The class layer
--
--   - `MinorClosed K : Prop := ∀ ⦃G⦄, G ∈ K → ∀ H, IsMinor H G → H ∈ K` — Lovász §3.2: "We say that a class K of graphs is minor-closed if for every G ∈ K every minor of G also belongs to K."
--   - `AvoidsMinors G ℱ : Prop := ∀ H ∈ ℱ, ¬ IsMinor H G` — "$G$ does not contain any of $G_1, G_2, \dots$ as a minor".
--   - `ExcludedMinorCharacterization ℱ K : Prop := ∀ G, G ∈ K ↔ AvoidsMinors G ℱ` — "the graphs $G_1, G_2, \dots$ characterize K as excluded minors".
--   - `FiniteSupport K : Prop := ∀ ⦃G⦄, G ∈ K → G.support.Finite` — the formal counterpart of "class of finite graphs": graphs live on a fixed vertex type, and a graph is finite when its support (vertices of positive degree) is finite.
--   - `MinorMinimalExcluded K : Set (SimpleGraph ℕ) := {H | H ∉ K ∧ ∀ J, IsMinor J H → J = H ∨ J ∈ K}` — "those graphs not in K for which every proper minor is in K", the unique minimal excluded-minor list.
--
--   ## The excluded minors of Kuratowski's theorem
--
--   - `K5 : SimpleGraph ℕ := SimpleGraph.fromRel (fun a b => a < 5 ∧ b < 5)` — the complete graph on $\{0,1,2,3,4\}$ (all other naturals isolated).
--   - `K33 : SimpleGraph ℕ` — complete bipartite $K_{3,3}$ between $\{0,1,2\}$ and $\{3,4,5\}$.
--
--   ## The topological layer (opaque, documented)
--
--   - `Planar : SimpleGraph ℕ → Prop` — embeddability in the plane (equivalently the sphere); intended meaning: a drawing with vertices as distinct points and edges as internally disjoint arcs. Its documented interactions are Wagner's minor reformulation of Kuratowski's theorem (milestone 2) and minor-closedness.
--   - `Surface : Type`, `EmbedsInSurface : SimpleGraph ℕ → Surface → Prop` — a closed compact surface and embeddability in it (the surfaces of Corollary 6).
--
--   ## Elementary lemma
--
--   - `isMinor_rfl G : IsMinor G G` — "$G$ is a minor of itself" (Lovász §2: "In particular, G is a minor of itself"): branch sets are singletons. Fully proved in the bundle.
--
--   ## Modeling conventions
--
--   The survey allows parallel edges and loops; following the published GM5 bundle we work
--   with `SimpleGraph`, on which the excluded-minor theory is standardly equivalent. A class
--   of finite graphs is a subset of `SimpleGraph ℕ` whose members have finite support: fixing
--   the countable vertex universe $\mathbb{N}$ amounts to choosing a labeling per isomorphism
--   class, and since `IsMinor` quantifies over the minor's own vertex type, "isomorphic to a
--   minor" is built in. "Proper minor" becomes `IsMinor J H → J = H ∨ J ∈ K` under this
--   labeling convention.
-- source:
--   László Lovász, "Graph minor theory," Bull. Amer. Math. Soc. 43 (2006), 75-86, https://doi.org/10.1090/S0273-0979-05-01088-8; minor relation from the published bundle RobertsonSeymour1986_GM5_IsMinor (Graph Minors. V, J. Combin. Theory Ser. B 41 (1986), Sect. 1, p. 92)

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor

set_option autoImplicit false

/-!
# Graph minor theory — core definitions

Source: László Lovász, "Graph minor theory," *Bulletin of the American Mathematical
Society* **43** (2006), 75–86, https://doi.org/10.1090/S0273-0979-05-01088-8.
Verbatim:

> "A monumental project in graph theory was recently completed. The project, started
> by Robertson and Seymour, and later joined by Thomas, led to entirely new concepts
> and a new way of looking at graph theory. The motivating problem was Kuratowski's
> characterization of planar graphs, and a far-reaching generalization of this,
> conjectured by Wagner: If a class of graphs is minor-closed (i.e., it is closed
> under deleting and contracting edges), then it can be characterized by a finite
> number of excluded minors."

> "Yet another formulation of this result is that in every infinite set
> {G1, G2, ...} of finite graphs there are two graphs such that one is a minor of
> the other."

> "For every minor-closed class K there is a unique minimal list of excluded minors
> characterizing it: this consists of those graphs not in K for which every proper
> minor is in K. Theorem 4 asserts that the set of minor-minimal graphs not in K is
> finite."

This bundle, in namespace `LovaszGM`, formalizes the class layer of the survey on
top of the platform's published branch-set minor definition
`RobertsonSeymour1986.GM5.IsMinor` (Robertson–Seymour, *Graph Minors. V. Excluding a
Planar Graph*, J. Combin. Theory Ser. B 41 (1986), Sect. 1, p. 92: "A graph is a
minor of another if the first can be obtained by contraction from a subgraph of the
second"):

* `MinorClosed`, `AvoidsMinors`, `ExcludedMinorCharacterization` — minor-closed
  classes of graphs and their finite/infinite excluded-minor characterizations;
* `FiniteSupport` — the formal counterpart of "finite graph": since graphs live on a
  fixed vertex type, a graph is finite when its support (the set of vertices of
  positive degree) is finite; a *class of finite graphs* is a set of graphs all of
  whose members have finite support;
* `MinorMinimalExcluded` — "those graphs not in K for which every proper minor is in
  K", the (unique) minimal excluded-minor list of a minor-closed class;
* `K5`, `K33` — the two excluded minors of Kuratowski's theorem (Theorem 1 of the
  survey, in Wagner's minor reformulation of §3.1);
* the opaque predicates `Planar`, `Surface`, `EmbedsInSurface` for the topological
  layer (embeddability in the plane, resp. in a closed compact surface), whose
  intended meaning is documented at each declaration.

Modeling conventions.  The survey allows multigraphs; following the published GM5
bundle we work with `SimpleGraph`, on which the excluded-minor theory is standardly
equivalent.  A class of (finite) graphs is modeled as a subset of `SimpleGraph ℕ`
(fixing the countable vertex universe `ℕ` amounts to choosing a labeling of each
isomorphism class; "up to isomorphism" statements about minors become statements
about `SimpleGraph ℕ` directly, since `GM5.IsMinor` quantifies over the minor's own
vertex type and so builds in "isomorphic to").
-/

namespace LovaszGM

open RobertsonSeymour1986.GM5

variable {V : Type}

/-! ### The class layer -/

/-- A class `K` of graphs is *minor-closed* (Lovász §3.2: "We say that a class K of
graphs is minor-closed if for every G ∈ K every minor of G also belongs to K").  We
use the published branch-set minor `GM5.IsMinor`. -/
def MinorClosed (K : Set (SimpleGraph V)) : Prop :=
  ∀ ⦃G : SimpleGraph V⦄, G ∈ K → ∀ H : SimpleGraph V, IsMinor H G → H ∈ K

/-- The graph `G` *avoids* the family `ℱ` as minors (Lovász §3.2: "the class K of
graphs that do not contain any of G1, G2, ... as a minor"). -/
def AvoidsMinors (G : SimpleGraph V) (ℱ : Set (SimpleGraph V)) : Prop :=
  ∀ H ∈ ℱ, ¬ IsMinor H G

/-- The family `ℱ` *characterizes* the class `K` as excluded minors (Lovász §3.2:
"we'll say that the graphs G1, G2, ... characterize K as excluded minors"). -/
def ExcludedMinorCharacterization (ℱ K : Set (SimpleGraph V)) : Prop :=
  ∀ G : SimpleGraph V, G ∈ K ↔ AvoidsMinors G ℱ

/-- The formal counterpart of "class of finite graphs": every member of `K` has
finite support.  (Graphs live on a fixed vertex type; a graph is finite when only
finitely many of its vertices have positive degree.) -/
def FiniteSupport (K : Set (SimpleGraph V)) : Prop :=
  ∀ ⦃G : SimpleGraph V⦄, G ∈ K → G.support.Finite

/-- The *minor-minimal* graphs outside `K` (Lovász §3.2: "this consists of those
graphs not in K for which every proper minor is in K"): `H` is in `MinorMinimalExcluded K`
iff `H ∉ K` and every minor `J` of `H` is either `H` itself (up to the labeling, i.e.
`J = H`) or belongs to `K`. -/
def MinorMinimalExcluded (K : Set (SimpleGraph ℕ)) : Set (SimpleGraph ℕ) :=
  {H | H ∉ K ∧ ∀ J : SimpleGraph ℕ, IsMinor J H → J = H ∨ J ∈ K}

/-! ### The excluded minors of Kuratowski's theorem -/

/-- The complete graph `K₅` on the vertices `{0, 1, 2, 3, 4}` (all other naturals are
isolated). -/
def K5 : SimpleGraph ℕ := SimpleGraph.fromRel (fun a b => a < 5 ∧ b < 5)

/-- The complete bipartite graph `K_{3,3}` between `{0, 1, 2}` and `{3, 4, 5}` (all
other naturals are isolated). -/
def K33 : SimpleGraph ℕ :=
  SimpleGraph.fromRel (fun a b => (a < 3 ∧ 3 ≤ b ∧ b < 6) ∨ (b < 3 ∧ 3 ≤ a ∧ a < 6))

/-! ### The topological layer -/

/-- Embeddability of a graph in the plane (equivalently, in the sphere).  Opaque in
the house style of this workspace: its intended meaning is the standard topological
one (a drawing of the graph in the plane with vertices as distinct points and edges
as internally disjoint arcs meeting only at shared endpoints), and its documented
interactions are (i) Wagner's minor reformulation of Kuratowski's theorem
(milestone `kuratowski_wagner`) and (ii) minor-closedness. -/
opaque Planar : SimpleGraph ℕ → Prop

/-- A closed compact surface (the surfaces of Corollary 6 of the survey: "For every
closed compact surface there is a finite list of graphs such that a graph G is
embeddable in this surface if and only if it does not contain any of these as a
minor"). -/
opaque Surface : Type

/-- Embeddability of the graph `G` in the closed compact surface `S`, with the
standard topological meaning. -/
opaque EmbedsInSurface : SimpleGraph ℕ → Surface → Prop

/-! ### Elementary lemmas about the minor relation -/

/-- The minor relation is reflexive (`G` is a minor of itself; Lovász §2: "In
particular, G is a minor of itself"): take each branch set to be a singleton. -/
theorem isMinor_rfl (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨fun w => {w}, ⟨fun w => ⟨⟨w, rfl⟩, ?conn⟩, ?disj,
    fun a b h => ⟨a, rfl, b, rfl, h⟩⟩⟩
  case conn =>
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨w, rfl⟩, fun z => ?_⟩
    have hz : z = ⟨w, rfl⟩ := Subtype.ext (Set.mem_singleton_iff.1 z.2)
    subst hz
    exact SimpleGraph.Reachable.refl _
  case disj =>
    intro a b hab
    refine Set.disjoint_left.2 fun x hx hxy => hab ?_
    have h1 : x = a := Set.mem_singleton_iff.1 hx
    have h2 : x = b := Set.mem_singleton_iff.1 hxy
    exact h1.symm.trans h2

end LovaszGM


