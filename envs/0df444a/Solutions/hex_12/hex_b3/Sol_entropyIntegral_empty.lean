-- Prove2me | solution 1 for entropyIntegral_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:10.858822+00:00
-- url     : https://prove2.me/submissions/99a053b7-6aad-43d5-9da1-848f0cb84bfc

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_1a.hex_21.Thm_metricEntropy_empty

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution (D : ℝ) : entropyIntegral (∅ : Set A) D = 0 := by
  unfold entropyIntegral entropyIntegralENNReal dudleyIntegrand sqrtEntropy
  simp only [metricEntropy_empty, Real.sqrt_zero, ENNReal.ofReal_zero, lintegral_zero,
    ENNReal.toReal_zero]
