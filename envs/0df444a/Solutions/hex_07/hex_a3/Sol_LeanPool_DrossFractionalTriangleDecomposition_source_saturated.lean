-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.source_saturated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:42.979472+00:00
-- url     : https://prove2.me/submissions/a44cc139-dbd1-4797-a9f9-af2bcadb28f8

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Theorems.hex_cf.hex_36.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_eq_zero_of_notMem
public import Theorems.hex_ad.hex_6e.Thm_LeanPool_DrossFractionalTriangleDecomposition_value_eq_source_sum
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (hF : F.value = demand G wΔ) :
    ∀ e : Sym2 V, F.f Ghat.src (Ghat.edge e) =
      max ((triThrough G e : ℝ) * wΔ - 1) 0 := by
  have hle : ∀ e : Sym2 V, F.f Ghat.src (Ghat.edge e) ≤
      max ((triThrough G e : ℝ) * wΔ - 1) 0 :=
    fun e => F.capacitated Ghat.src (Ghat.edge e)
  have hdemand : demand G wΔ =
      ∑ e : Sym2 V, max ((triThrough G e : ℝ) * wΔ - 1) 0 := by
    rw [demand]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    rw [triThrough_eq_zero_of_notMem G he]
    simp
  have hsum : ∑ e : Sym2 V, F.f Ghat.src (Ghat.edge e) =
      ∑ e : Sym2 V, max ((triThrough G e : ℝ) * wΔ - 1) 0 := by
    rw [← value_eq_source_sum, hF, hdemand]
  intro e
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum e (Finset.mem_univ e)
end LeanPool.DrossFractionalTriangleDecomposition
