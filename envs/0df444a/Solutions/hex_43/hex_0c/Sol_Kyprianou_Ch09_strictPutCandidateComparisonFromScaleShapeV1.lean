-- Prove2me | solution 1 for Kyprianou.Ch09.strictPutCandidateComparisonFromScaleShapeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:37:16.09268+00:00
-- url     : https://prove2.me/submissions/0d1fd26a-1717-4f85-8738-e9fa849036ac

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_2f.hex_07.Thm_Kyprianou_Ch09_weightedScaleShapeStrictMonoV1
import Theorems.hex_15.hex_0b.Thm_Kyprianou_Ch09_expWeightedScaleTailStrictV1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set Kyprianou.Ch09
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (K z δ : ℝ) (W : ℝ → ℝ)
    (hψ : 0 < ψ 1) (hK : 0 < K)
    (hW : B1.IsScale ψ 0 W) (hmon : MonotoneOn W (Ici 0))
    (hrise : ∀ t > 0, ∃ s, t < s ∧ W t < W s)
    (hδ : B1.gamePenaltyAt K (ψ 1) z W = δ) :
    ∀ x < Real.log K, δ < B1.putLowPenaltyValue K (ψ 1) z δ x W := by
  obtain ⟨hInt,hEq⟩ := hW.2.2.2 1 zero_le_one (by simpa using hψ)
  have hI : IntegrableOn (fun y : ℝ => Real.exp (-y) * W y) (Ioi 0) := by
    simpa only [one_mul, neg_one_mul, IntegrableOn, restrict_Ioi_eq_restrict_Ici] using hInt
  have hN : (∫ y in Ioi (0 : ℝ), Real.exp (-y) * W y) = (ψ 1)⁻¹ := by
    simpa only [one_mul, neg_one_mul, sub_zero, restrict_Ioi_eq_restrict_Ici] using hEq
  have hA := weightedScaleShapeStrictMonoV1 (ψ 1) W hψ hW.1 hW.2.2.1 hI hN
    (fun t ht => expWeightedScaleTailStrictV1 W t
      (hmon.mono (Ici_subset_Ici.mpr ht.le))
      (hI.mono_set (fun _ hy => ht.trans hy)) (hrise t ht))
  intro x hx
  have hlt := hA (sub_lt_sub_right hx z)
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos z)
  have hExp (y : ℝ) : Real.exp z * Real.exp (y - z) = Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [← mul_assoc, hExp] at hmul
  rw [Real.exp_log hK] at hmul
  unfold B1.putLowPenaltyValue
  rw [if_pos hx, ← hδ]
  unfold B1.putGameCandidate B1.gamePenaltyAt
  nlinarith only [hmul]
