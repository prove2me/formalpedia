-- Prove2me | solution 1 for Kyprianou.Ch05.creepingPhiPositiveAllV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:55:52.657833+00:00
-- url     : https://prove2.me/submissions/49ff618c-7c03-4a71-9fb5-bd92dd38c4c6

import Theorems.hex_40.hex_47.Thm_Kyprianou_Ch05_killedSubordinatorRealLaplaceAnchorV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- For every positive Laplace argument the exponential deficit is integrable against the Levy measure and strictly positive on its positive support. Infinite activity gives strictly positive exponent. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (θ : ℝ) (hθ : 0 < θ) :
    0 < Phi θ := by
  have hi := (killedSubordinatorRealLaplaceAnchorV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw).1
  have hnonneg (z : ℝ) (hz : 0 < z) : 0 ≤ 1 - Real.exp (-θ*z) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hz.le
  have hfi : Integrable (fun z : ℝ => 1 - Real.exp (-θ*z)) (Pi.restrict (Ioi 0)) := by
    apply (hi.const_mul (max 1 θ)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz' : 0 < z := hz
    rw [Real.norm_eq_abs,abs_of_nonneg (hnonneg z hz'),abs_of_nonneg hz'.le]
    rcases le_total z 1 with h | h
    · rw [min_eq_right h]
      have hle := Real.add_one_le_exp (-θ*z)
      have hb := mul_le_mul_of_nonneg_right (le_max_right 1 θ) hz'.le
      linarith
    · rw [min_eq_left h,mul_one]
      linarith [Real.exp_pos (-θ*z),le_max_left (1 : ℝ) θ]
  have hsup : Ioi (0 : ℝ) ⊆ Function.support (fun z : ℝ => 1 - Real.exp (-θ*z)) := by
    intro z hz
    have he : Real.exp (-θ*z) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hθ) hz)
    exact ne_of_gt (sub_pos.mpr he)
  have hmass : 0 < (Pi.restrict (Ioi (0 : ℝ)))
      (Function.support (fun z : ℝ => 1 - Real.exp (-θ*z))) := by
    have hle := measure_mono (μ := Pi.restrict (Ioi (0 : ℝ))) hsup
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, hInfinite] at hle
    exact lt_of_lt_of_le ENNReal.zero_lt_top hle
  have hpos := (integral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz; exact hnonneg z hz)
    hfi).mpr hmass
  rw [hTriplet.2.2.2.2 θ hθ.le]
  linarith [hTriplet.1,mul_nonneg hTriplet.2.1 hθ.le]
