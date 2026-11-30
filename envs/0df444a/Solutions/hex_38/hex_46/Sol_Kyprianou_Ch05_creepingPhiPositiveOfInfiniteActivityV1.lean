-- Prove2me | solution 1 for Kyprianou.Ch05.creepingPhiPositiveOfInfiniteActivityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:22.966869+00:00
-- url     : https://prove2.me/submissions/cf3f35ef-888d-466d-bf20-ddbfdf889dd7

import Theorems.hex_40.hex_47.Thm_Kyprianou_Ch05_killedSubordinatorRealLaplaceAnchorV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Infinite activity gives positive measure to the support of the integrable positive exponential deficit. The triplet drift and killing terms are nonnegative. -/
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
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤) :
    0 < Phi 1 := by
  have hi := (killedSubordinatorRealLaplaceAnchorV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw).1
  have hnonneg (z : ℝ) (hz : 0 < z) : 0 ≤ 1 - Real.exp (-z) := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hfi : Integrable (fun z : ℝ => 1 - Real.exp (-z)) (Pi.restrict (Ioi 0)) :=
    hi.mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg z hz), abs_of_nonneg hz.le]
      exact le_min (by linarith [Real.exp_pos (-z)]) (by linarith [Real.add_one_le_exp (-z)]))
  have hsup : Ioi (0 : ℝ) ⊆ Function.support (fun z : ℝ => 1 - Real.exp (-z)) := by
    intro z hz
    have he : Real.exp (-z) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith [show 0 < z from hz])
    exact ne_of_gt (sub_pos.mpr he)
  have hmass : 0 < (Pi.restrict (Ioi (0 : ℝ)))
      (Function.support (fun z : ℝ => 1 - Real.exp (-z))) := by
    have hle := measure_mono (μ := Pi.restrict (Ioi (0 : ℝ))) hsup
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, hInfinite] at hle
    exact lt_of_lt_of_le ENNReal.zero_lt_top hle
  have hpos := (integral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz; exact hnonneg z hz)
    hfi).mpr hmass
  rw [hTriplet.2.2.2.2 1 (by norm_num)]
  simp only [neg_mul, one_mul, mul_one]
  linarith [hTriplet.1, hTriplet.2.1]

