-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_minDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:33:24.805013+00:00
-- url     : https://prove2.me/submissions/c4a8ab5c-aba8-48bb-8e08-60076077e94c

module
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Theorems.hex_b1.hex_29.Thm_LeanPool_DrossFractionalTriangleDecomposition_peeled_heavy_triangle_degree_add_two
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hu : G.minDegree + 2 ≤ G.degree u)
    (hv : G.minDegree + 2 ≤ G.degree v)
    (hw : G.minDegree + 2 ≤ G.degree w) :
    (G.deleteEdges (triEdges {u, v, w})).minDegree = G.minDegree := by
  apply Nat.le_antisymm
  · exact minDegree_le_minDegree (deleteEdges_le _)
  · refine @le_minDegree_of_forall_le_degree V (G.deleteEdges (triEdges {u, v, w}))
      _ _ ⟨u⟩ G.minDegree ?_
    intro x
    by_cases hx : x = u ∨ x = v ∨ x = w
    · rcases hx with hx | hx | hx
      · have hb := peeled_heavy_triangle_degree_add_two G (u := u) (v := v) (w := w) (x := u)
        subst x
        omega
      · have hb := peeled_heavy_triangle_degree_add_two G (u := u) (v := v) (w := w) (x := v)
        subst x
        omega
      · have hb := peeled_heavy_triangle_degree_add_two G (u := u) (v := v) (w := w) (x := w)
        subst x
        omega
    · have hxu : x ≠ u := fun h => hx (Or.inl h)
      have hxv : x ≠ v := fun h => hx (Or.inr (Or.inl h))
      have hxw : x ≠ w := fun h => hx (Or.inr (Or.inr h))
      have hdeg : (G.deleteEdges (triEdges {u, v, w})).degree x = G.degree x := by
        rw [← G.card_neighborFinset_eq_degree,
          ← (G.deleteEdges _).card_neighborFinset_eq_degree]
        congr 1
        ext y
        simp only [mem_neighborFinset, deleteEdges_adj]
        constructor
        · exact And.left
        · intro hxy
          refine ⟨hxy, ?_⟩
          intro he
          have he' : s(x, y) ∈ triEdges {u, v, w} := he
          rw [triEdges, mem_filter] at he'
          have hxmem := (mem_sym2_iff.mp he'.1) x (by simp)
          simp only [mem_insert, mem_singleton] at hxmem
          exact hxmem.elim hxu (fun h => h.elim hxv hxw)
      rw [hdeg]
      exact G.minDegree_le_degree x
end LeanPool.DrossFractionalTriangleDecomposition
