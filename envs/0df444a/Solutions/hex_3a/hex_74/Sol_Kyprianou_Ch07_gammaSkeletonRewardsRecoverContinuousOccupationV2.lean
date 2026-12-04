-- Prove2me | solution 1 for Kyprianou.Ch07.gammaSkeletonRewardsRecoverContinuousOccupationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:08:22.816679+00:00
-- url     : https://prove2.me/submissions/075ef391-2c05-4afd-8e85-94fc9698ab80

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_a4.hex_05.Thm_Kyprianou_Ch01_gammaArrivalPointwiseENNRealSum
import Theorems.hex_58.hex_cc.Thm_Kyprianou_Ch01_gammaArrivalDensityMeasurablePublic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (g : ℝ → ENNReal) (hg : Measurable g) :
    (∑' n : ℕ, ∫⁻ t in Ici (0 : ℝ), LevyFoundations.arrivalGammaDensity 1 n t * g t) =
      ∫⁻ t in Ici (0 : ℝ), g t := by
  have hm (n : ℕ) : Measurable (fun t : ℝ => LevyFoundations.arrivalGammaDensity 1 n t * g t) :=
    (Kyprianou.Ch01.gammaArrivalDensityMeasurablePublic 1 n).mul hg
  rw [← lintegral_tsum (fun n => (hm n).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have h := Kyprianou.Ch01.gammaArrivalPointwiseENNRealSum 1 t (by norm_num) ht
  rw [ENNReal.tsum_mul_right, h, ENNReal.ofReal_one, one_mul]

