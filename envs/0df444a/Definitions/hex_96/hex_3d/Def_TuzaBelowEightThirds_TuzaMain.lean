-- Prove2me | Definitions.hex_96.hex_3d.Def_TuzaBelowEightThirds_TuzaMain
-- name    : TuzaBelowEightThirds_TuzaMain
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T10:55:20.637292+00:00
-- url     : https://prove2.me/theorems/963da336-7fad-5b77-8eae-ea824d8c2dda
-- title:
--   Upstream Erdős Problem #167 Predicate Definitions and Set-Based Packing Equivalence
-- statement:
--   This module defines the external compatibility predicates matching the `FormalConjectures` specification of Erdős Problem #167 (Tuza's conjecture) directly on Mathlib's `SimpleGraph V`. The predicate `UpstreamTrianglePacking G P` characterizes a triangle packing via pairwise vertex intersections: every $T \in P$ is a $3$-clique of $G$ (`G.IsNClique 3 T`) and distinct triangles $S, T \in P$ satisfy $|S \cap T| \le 1$. Correspondingly, `UpstreamCanBeMadeTriangleFree G m` asserts the existence of an edge finset $E \subseteq E(G)$ of cardinality at most $m$ whose deletion leaves $G$ $3$-clique-free (`CliqueFree 3`).
--
--   To allow top-level statements requiring no decidability typeclasses whatsoever, `UpstreamTrianglePackingSet G P` replaces the finset-cardinality intersection condition by the set-theoretic subsingleton requirement that $(S \cap T : \mathrm{Set}\,V)$ contains at most one vertex for all distinct $S, T \in P$, needing neither `[DecidableEq V]` nor `[DecidableRel G.Adj]`. The bundled equivalence theorem `upstreamTrianglePackingSet_iff` proves that `UpstreamTrianglePackingSet G P` and `UpstreamTrianglePacking G P` are logically equivalent whenever `[DecidableEq V]` is present, enabling zero-extra-typeclass wrappers for the main universal bounds.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 8 / TuzaMain.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]


end MainTheorems


section UpstreamFormalConjectures

/-- Upstream-shaped triangle packing predicate matching `FormalConjectures/ErdosProblems/167.lean`:
every member is a 3-clique of `G`, and distinct members share at most one vertex. -/
def UpstreamTrianglePacking {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, G.IsNClique 3 T) ∧
  (P : Set (Finset V)).Pairwise (fun S T => (S ∩ T).card ≤ 1)

/-- Upstream-shaped edge-deletion predicate matching `FormalConjectures/ErdosProblems/167.lean`:
there exists a subset `E` of `G.edgeSet` of cardinality at most `m` whose deletion
makes `G` triangle-free. -/
def UpstreamCanBeMadeTriangleFree {V : Type*}
    (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ E : Finset (Sym2 V),
    (E : Set (Sym2 V)) ⊆ G.edgeSet ∧ E.card ≤ m ∧ (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3

/-- Zero-decidability-typeclass `Set`-based variant of `UpstreamTrianglePacking`, requiring
neither `[DecidableEq V]` nor `[DecidableRel G.Adj]`. -/
def UpstreamTrianglePackingSet {V : Type*}
    (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, G.IsNClique 3 T) ∧
  (P : Set (Finset V)).Pairwise (fun S T => ((S : Set V) ∩ (T : Set V)).Subsingleton)


/-- Exact equivalence between `UpstreamTrianglePackingSet` and `UpstreamTrianglePacking`. -/
theorem upstreamTrianglePackingSet_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Finset (Finset V)) :
    UpstreamTrianglePackingSet G P ↔ UpstreamTrianglePacking G P := by
  constructor
  · rintro ⟨hcliq, hpw⟩
    refine ⟨hcliq, fun S hS T hT hne => Finset.card_le_one.mpr ?_⟩
    intro x hx y hy
    exact hpw hS hT hne (Finset.mem_inter.mp hx) (Finset.mem_inter.mp hy)
  · rintro ⟨hcliq, hpw⟩
    refine ⟨hcliq, fun S hS T hT hne => ?_⟩
    intro x hx y hy
    exact Finset.card_le_one.mp (hpw hS hT hne) x (Finset.mem_inter.mpr hx) y (Finset.mem_inter.mpr hy)


end UpstreamFormalConjectures


end TuzaEndToEnd

end TuzaBelowEightThirds


