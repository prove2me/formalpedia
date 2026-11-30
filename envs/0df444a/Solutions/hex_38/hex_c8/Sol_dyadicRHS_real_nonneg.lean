-- Prove2me | solution 1 for dyadicRHS_real_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:07.757443+00:00
-- url     : https://prove2.me/submissions/bab4222a-6f7f-4cf2-bfd1-4338a8b2ab50

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_33.hex_bf.Thm_sqrtEntropy_nonneg

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} (hD : 0 < D) (K : ℕ) :
    0 ≤ dyadicRHS_real s D K := by
  unfold dyadicRHS_real
  apply add_nonneg
  · apply mul_nonneg (le_of_lt hD)
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (sqrtEntropy_nonneg _ _)
  · apply mul_nonneg
    · apply mul_nonneg (le_of_lt hD) (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
    · exact sqrtEntropy_nonneg _ _
