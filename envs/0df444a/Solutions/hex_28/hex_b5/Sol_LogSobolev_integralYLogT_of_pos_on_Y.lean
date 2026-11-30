-- Prove2me | solution 1 for LogSobolev.integralYLogT_of_pos_on_Y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:41.0623+00:00
-- url     : https://prove2.me/submissions/afa63398-b8d3-45d7-a636-32c2c0422b11

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
attribute [local simp] LogSobolev.logExtendedReal_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution (Y T : Ω → ℝ)
    (hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    integralYLogT μ Y T =
      ((∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ) : ℝ) := by
  simp only [integralYLogT, if_pos hT_pos_on_Y]
end LogSobolev
