-- Prove2me | solution 1 for WassermanFaust.SignedGraph.isBalanced_iff_exists_bipartition
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:12:27.308296+00:00
-- url     : https://prove2.me/submissions/1682eaef-b1ff-45e5-9fb4-15586e106eab

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance
import Theorems.hex_9b.hex_25.Thm_WassermanFaust_SignedGraph_isBalanced_iff_forall_closedWalk
import Theorems.hex_5d.hex_2d.Thm_WassermanFaust_SignedGraph_cast_negCount_of_bipartition

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

lemma negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    S.negCount (Walk.cons h p) = S.negCount p + if S.negative s(u, v) then 1 else 0 := by
  simp [negCount, List.countP_cons]

lemma cast_negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    (S.negCount (Walk.cons h p) : ZMod 2) = S.sgn s(u, v) + S.negCount p := by
  rw [negCount_cons, sgn]; split_ifs <;> push_cast <;> ring

lemma negCount_append {u v w : V} (p : S.graph.Walk u v) (q : S.graph.Walk v w) :
    S.negCount (p.append q) = S.negCount p + S.negCount q := by
  simp [negCount, Walk.edges_append]

lemma negCount_reverse {u v : V} (p : S.graph.Walk u v) :
    S.negCount p.reverse = S.negCount p := by
  simp [negCount, Walk.edges_reverse]

lemma negCount_copy {u v u' v' : V} (p : S.graph.Walk u v) (hu : u = u') (hv : v = v') :
    S.negCount (p.copy hu hv) = S.negCount p := by
  simp [negCount, Walk.edges_copy]

end SignedGraph

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

variable {D}

end SignedDigraph

end WassermanFaust
end

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution :
    S.IsBalanced ↔ ∃ A : Set V,
      ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ (u ∈ A ↔ v ∉ A)) := by
  classical
  constructor
  · intro hS
    rw [isBalanced_iff_forall_closedWalk] at hS
    -- In each connected component, measure the parity of a fixed walk from a chosen root.
    let root : V → V := fun v => (S.graph.connectedComponentMk v).out
    have hreach : ∀ v, S.graph.Reachable (root v) v := fun v =>
      ConnectedComponent.exact (Quot.out_eq (S.graph.connectedComponentMk v))
    let W : ∀ v, S.graph.Walk (root v) v := fun v => (hreach v).some
    refine ⟨{v | (S.negCount (W v) : ZMod 2) = 1}, fun u v huv => ?_⟩
    have hr : root u = root v := by
      simp only [root, ConnectedComponent.connectedComponentMk_eq_of_adj huv]
    have hc := hS _ ((W u).append ((Walk.cons huv (W v).reverse).copy rfl hr.symm))
    rw [IsPositive, ← ZMod.natCast_eq_zero_iff_even, negCount_append, negCount_copy] at hc
    push_cast at hc
    rw [cast_negCount_cons, negCount_reverse, sgn] at hc
    simp only [Set.mem_ofPred_eq]
    generalize (S.negCount (W u) : ZMod 2) = a at hc
    generalize (S.negCount (W v) : ZMod 2) = b at hc
    revert hc
    cases S.negative s(u, v) <;> revert a b <;> decide
  · rintro ⟨A, hA⟩ u c _
    rw [IsPositive, ← ZMod.natCast_eq_zero_iff_even, cast_negCount_of_bipartition hA]
    split_ifs <;> decide
