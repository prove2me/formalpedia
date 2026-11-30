-- Prove2me | solution 1 for LogSobolev.entropy_sub_eq_entropy_expMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:49.771658+00:00
-- url     : https://prove2.me/submissions/a210a738-34d0-4b93-9c96-68eb9d2d1ce7

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_e6.hex_2b.Thm_LogSobolev_integral_expMeasure

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (U Y : Ω → ℝ) (hU_meas : Measurable U) (_hY_meas : Measurable Y)
    (_hU_exp_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hUY_int : Integrable (fun ω => U ω * Y ω) μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    entropy μ Y - ∫ ω, U ω * Y ω ∂μ =
    entropy (expMeasure μ U) (fun ω => Y ω * exp (-U ω)) := by
  let ν := expMeasure μ U
  unfold entropy
  -- First compute ∫ g dν = ∫ Y dμ where g = Y * e^{-U}
  have h_int_g : ∫ ω, Y ω * exp (-U ω) ∂ν = ∫ ω, Y ω ∂μ := by
    rw [integral_expMeasure U (fun ω => Y ω * exp (-U ω)) hU_meas]
    congr 1
    ext ω
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  -- Next compute ∫ g log g dν
  have h_int_glogg : ∫ ω, (Y ω * exp (-U ω)) * log (Y ω * exp (-U ω)) ∂ν =
      ∫ ω, Y ω * log (Y ω) ∂μ - ∫ ω, U ω * Y ω ∂μ := by
    rw [integral_expMeasure U _ hU_meas]
    have h_eq : ∀ᵐ ω ∂μ, (Y ω * exp (-U ω)) * log (Y ω * exp (-U ω)) * exp (U ω) =
        Y ω * log (Y ω) - U ω * Y ω := by
      filter_upwards [hY_nn] with ω hY_nn_ω
      by_cases hY_zero : Y ω = 0
      · simp [hY_zero]
      · have hY_pos : 0 < Y ω := hY_nn_ω.lt_of_ne' hY_zero
        have hexp_cancel : exp (-U ω) * exp (U ω) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        rw [log_mul (ne_of_gt hY_pos) (ne_of_gt (exp_pos _)), log_exp]
        calc (Y ω * exp (-U ω)) * (log (Y ω) + -U ω) * exp (U ω)
            = Y ω * (exp (-U ω) * exp (U ω)) * (log (Y ω) - U ω) := by ring
          _ = Y ω * 1 * (log (Y ω) - U ω) := by rw [hexp_cancel]
          _ = Y ω * log (Y ω) - U ω * Y ω := by ring
    rw [integral_congr_ae h_eq, integral_sub hY_log_int hUY_int]
  rw [h_int_g, h_int_glogg]
  ring
end LogSobolev
