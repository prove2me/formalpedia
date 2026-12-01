-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.edgeNode_flow_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:26:04.666212+00:00
-- url     : https://prove2.me/submissions/2e622d4b-4633-4f19-8fcf-1ff8a7173399

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Theorems.hex_e7.hex_ef.Thm_LeanPool_DrossFractionalTriangleDecomposition_sink_saturated
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_07.hex_a3.Thm_LeanPool_DrossFractionalTriangleDecomposition_source_saturated
public import Theorems.hex_cc.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_sum_Ghat
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    [Fintype V]
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (hF : F.value = demand G wΔ)
    {f₀ : Sym2 V} (hf₀ : f₀ ∈ G.edgeFinset) :
    ∑ e' : Sym2 V, F.f (Ghat.edge f₀) (Ghat.edge e') =
      (triThrough G f₀ : ℝ) * wΔ - 1 := by
  have hcons := F.conserved (Ghat.edge f₀) (by simp [drossNet]) (by simp [drossNet])
  rw [sum_Ghat (fun v => F.f (Ghat.edge f₀) v)] at hcons
  have hsrc : F.f (Ghat.edge f₀) Ghat.src =
      -(max ((triThrough G f₀ : ℝ) * wΔ - 1) 0) := by
    rw [F.skew (Ghat.edge f₀) Ghat.src, source_saturated G wΔ F hF f₀]
  have hsnk : F.f (Ghat.edge f₀) Ghat.snk =
      max (1 - (triThrough G f₀ : ℝ) * wΔ) 0 :=
    sink_saturated G wΔ hbal F hF f₀ hf₀
  rw [hsrc, hsnk] at hcons
  have hmax : max ((triThrough G f₀ : ℝ) * wΔ - 1) 0 -
      max (1 - (triThrough G f₀ : ℝ) * wΔ) 0 =
      (triThrough G f₀ : ℝ) * wΔ - 1 := by
    rcases le_total 0 ((triThrough G f₀ : ℝ) * wΔ - 1) with hz | hz
    · rw [max_eq_left hz, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right hz, max_eq_left (by linarith)]
      ring
  linarith [hcons, hmax]
end LeanPool.DrossFractionalTriangleDecomposition
