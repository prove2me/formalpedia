-- Prove2me | solution 1 for LogSobolev.bot_mem_dualEntropySetT_of_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:24.424761+00:00
-- url     : https://prove2.me/submissions/f1f6b9f3-ec7d-4894-9722-fee1c6f3c3fb

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_56.hex_6b.Thm_LogSobolev_integralYLogT_eq_bot

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (h_exists : ∃ T : Ω → ℝ, Measurable T ∧ (0 ≤ᵐ[μ] T) ∧ Integrable T μ ∧
                (0 < ∫ ω, T ω ∂μ) ∧ ¬∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    ⊥ ∈ dualEntropySetT μ Y := by
  obtain ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, hT_not_pos⟩ := h_exists
  refine ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, ?_⟩
  rw [integralYLogT_eq_bot Y T hT_not_pos]
end LogSobolev
