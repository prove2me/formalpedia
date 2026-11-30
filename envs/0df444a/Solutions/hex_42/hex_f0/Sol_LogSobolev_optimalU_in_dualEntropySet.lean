-- Prove2me | solution 1 for LogSobolev.optimalU_in_dualEntropySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:46.053046+00:00
-- url     : https://prove2.me/submissions/b7142049-10f5-46b1-ad0d-ab951607c8cb

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_5c.hex_18.Thm_LogSobolev_optimalU_measurable
import Theorems.hex_8b.hex_7a.Thm_LogSobolev_expIntegralEReal_optimalU_eq_one
import Theorems.hex_48.hex_6a.Thm_LogSobolev_integral_optimalU_mul_Y_eq_entropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    entropy μ Y ∈ dualEntropySet μ Y := by
  let mean := ∫ ω, Y ω ∂μ
  let U_opt := optimalU Y mean
  -- Define the real-valued part: u(ω) = log(Y ω) - log(mean) when Y > 0, and 0 otherwise
  let u : Ω → ℝ := fun ω => if 0 < Y ω then log (Y ω) - log mean else 0
  refine ⟨U_opt, optimalU_measurable Y hY_meas mean, ?_, u, ?_, ?_, ?_, ?_⟩
  · -- E[e^{U_opt}] = 1
    exact expIntegralEReal_optimalU_eq_one Y hY_nn hY_int hY_mean_pos
  · -- u is measurable
    apply Measurable.ite
    · exact measurableSet_lt measurable_const hY_meas
    · exact hY_meas.log.sub measurable_const
    · exact measurable_const
  · -- U_opt = u where Y > 0
    filter_upwards with ω
    intro hY_pos
    show optimalU Y mean ω = ((if 0 < Y ω then log (Y ω) - log mean else 0) : ℝ)
    simp only [optimalU, if_pos hY_pos]
  · -- u * Y is integrable
    have h_eq : (fun ω => u ω * Y ω) =ᵐ[μ] (optimalU_mul_Y_toReal Y mean) := by
      filter_upwards [hY_nn] with ω hY_nn_ω
      show (if 0 < Y ω then log (Y ω) - log mean else 0) * Y ω = optimalU_mul_Y_toReal Y mean ω
      simp only [optimalU_mul_Y_toReal]
      split_ifs with hY_pos
      · rfl
      · simp only [zero_mul]
    -- Show optimalU_mul_Y_toReal is integrable
    have h_eq2 : (fun ω => Y ω * log (Y ω) - log mean * Y ω) =ᵐ[μ] optimalU_mul_Y_toReal Y mean := by
      filter_upwards [hY_nn] with ω hY_nn_ω
      simp only [optimalU_mul_Y_toReal]
      split_ifs with hY_pos
      · ring
      · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    have h_int_toReal : Integrable (optimalU_mul_Y_toReal Y mean) μ :=
      Integrable.congr (hY_log_int.sub (hY_int.const_mul _)) h_eq2
    exact Integrable.congr h_int_toReal h_eq.symm
  · -- x = E[u * Y] = entropy
    have h_eq : ∀ᵐ ω ∂μ, u ω * Y ω = optimalU_mul_Y_toReal Y mean ω := by
      filter_upwards [hY_nn] with ω hY_nn_ω
      show (if 0 < Y ω then log (Y ω) - log mean else 0) * Y ω = optimalU_mul_Y_toReal Y mean ω
      simp only [optimalU_mul_Y_toReal]
      split_ifs with hY_pos
      · rfl
      · simp only [zero_mul]
    rw [integral_congr_ae h_eq]
    exact (integral_optimalU_mul_Y_eq_entropy Y hY_nn hY_int hY_log_int).symm
end LogSobolev
