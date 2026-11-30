-- Prove2me | solution 1 for Auto.aux_prismPoint_eq_prismPullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:03.011268+00:00
-- url     : https://prove2.me/submissions/4e8709ae-dd58-4c29-a68d-1adb3122fc48

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : RealVector k) (t : RealVector (n - k)) (u : RealVector k) (s : ℝ)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    prismPoint hk hkn (a, a + u) (aux_prismFiber s a t) h i =
      aux_prismPullback n k hkn h i u s (concatVector n k hkn a t) := by
  rw [← aux_concatVectorEquiv_apply n k hkn a t]
  simp [prismPoint, aux_prismPullback, aux_prismTailMap, aux_prismFiber]
end Auto
