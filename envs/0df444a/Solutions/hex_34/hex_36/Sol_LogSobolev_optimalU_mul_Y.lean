-- Prove2me | solution 1 for LogSobolev.optimalU_mul_Y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:00:53.474536+00:00
-- url     : https://prove2.me/submissions/f0f28e7d-18a1-49b6-ac8c-2ad2ba6a025c

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
omit [MeasurableSpace Ω]
namespace LogSobolev
theorem _root_.solution (Y : Ω → ℝ) (mean : ℝ) (hY_nn : 0 ≤ Y) (ω : Ω) :
    (optimalU Y mean ω) * (Y ω : EReal) =
    if 0 < Y ω then ((log (Y ω) - log mean) * Y ω : ℝ) else 0 := by
  unfold optimalU
  split_ifs with hY
  · -- Y ω > 0
    simp only [EReal.coe_mul]
  · -- Y ω ≤ 0 and Y ω ≥ 0 (from hY_nn), so Y ω = 0
    push Not at hY
    have hY_zero : Y ω = 0 := le_antisymm hY (hY_nn ω)
    simp only [hY_zero, EReal.coe_zero, mul_zero]
end LogSobolev
