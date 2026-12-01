-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.exists_flow_M_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:30:24.000372+00:00
-- url     : https://prove2.me/submissions/11430368-f29d-41d0-8a49-4aaa443f0e8b

module
public import Definitions.hex_08.hex_03.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactCutBound
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
public import Theorems.hex_91.hex_f6.Thm_LeanPool_DrossFractionalTriangleDecomposition_srcCut_capacity
public import Theorems.hex_81.hex_39.Thm_Contrib_MaxFlowMinCut_maxflow_eq_mincut
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_e7.hex_36.Thm_Contrib_MaxFlowMinCut_value_le_capacity
public import Theorems.hex_a4.hex_68.Thm_LeanPool_DrossFractionalTriangleDecomposition_cut_ge_M_exact
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) (wΔ : ℝ) (hwΔ : 0 < wΔ)
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hn20 : 20 ≤ Fintype.card V) (hmd2 : 2 ≤ G.minDegree)
    (hδ_eq : (Fintype.card V : ℝ) - G.minDegree = δ * (Fintype.card V : ℝ))
    (hmbound : 2 * (G.edgeFinset.card : ℝ)
      ≤ (1 - δ + 2 * δ ^ 2) * (Fintype.card V : ℝ) ^ 2 + 4 + (Fintype.card V : ℝ)
        - 6 * δ * (Fintype.card V : ℝ)) :
    ∃ F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ), F.value = demand G wΔ := by
  obtain ⟨F, C, hFC⟩ := Contrib.MaxFlowMinCut.maxflow_eq_mincut (drossNet G wΔ)
  refine ⟨F, le_antisymm ?_ ?_⟩
  · have hsrc := Contrib.MaxFlowMinCut.value_le_capacity F
      (⟨{Ghat.src}, by simp [drossNet], by simp [drossNet]⟩ :
        Contrib.MaxFlowMinCut.Cut (drossNet G wΔ))
    rwa [srcCut_capacity] at hsrc
  · rw [hFC]
    exact cut_ge_M_exact G h wΔ hwΔ hbal δ hδ0 hδ1 hn20 hmd2 hδ_eq hmbound C
end LeanPool.DrossFractionalTriangleDecomposition
