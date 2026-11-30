-- Prove2me | solution 1 for LogSobolev.entropy_nonneg_sub_integral_of_exp_constraint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:06.355803+00:00
-- url     : https://prove2.me/submissions/afd04f7c-1105-4ad8-8a32-425fc9b770e8

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_8e.hex_48.Thm_LogSobolev_expMeasureEReal_isProbabilityMeasure
import Theorems.hex_3e.hex_79.Thm_LogSobolev_exp_density_ae_lt_top
import Theorems.hex_07.hex_a1.Thm_LogSobolev_entropy_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    {Y : Ω → ℝ}
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ)
    {U : Ω → EReal} (hU_meas : Measurable U)
    (hU_exp_int : expIntegralEReal μ U = 1)
    {u : Ω → ℝ} (_hu_meas : Measurable u)
    (hU_eq_u : ∀ᵐ ω ∂μ, 0 < Y ω → U ω = (u ω : EReal))
    (hUY_int : Integrable (fun ω => u ω * Y ω) μ) :
    0 ≤ entropy μ Y - ∫ ω, u ω * Y ω ∂μ := by
  -- The tilted measure ν = e^U · μ is a probability measure
  have hν_prob : IsProbabilityMeasure (expMeasureEReal μ U) :=
    expMeasureEReal_isProbabilityMeasure U hU_meas hU_exp_int

  -- Define g = Y · e^{-u} on {Y > 0}, 0 elsewhere
  let g : Ω → ℝ := fun ω => if 0 < Y ω then Y ω * exp (-u ω) else 0

  -- The density (U ω).exp is a.e. finite
  have hU_exp_ne_top : expIntegralEReal μ U ≠ ⊤ := by simp [hU_exp_int]
  have h_density_ae_fin : ∀ᵐ ω ∂μ, (U ω).exp < ⊤ := exp_density_ae_lt_top hU_meas hU_exp_ne_top
  have h_density_meas : Measurable (fun ω => (U ω).exp) := Measurable.ereal_exp hU_meas

  -- Step 1: g ≥ 0 a.e. under ν
  have hg_nn : 0 ≤ᵐ[expMeasureEReal μ U] g := by
    simp only [expMeasureEReal, EventuallyLE, Pi.zero_apply]
    rw [ae_withDensity_iff h_density_meas]
    filter_upwards with ω _
    simp only [g]
    split_ifs with hY_pos
    · exact mul_nonneg (le_of_lt hY_pos) (le_of_lt (exp_pos _))
    · exact le_refl 0

  -- Step 2: Compute E_ν[g] = E_μ[Y]
  -- We use: ∫ g dν = ∫ g · (U ω).exp.toReal dμ
  have h_int_g : ∫ ω, g ω ∂(expMeasureEReal μ U) = ∫ ω, Y ω ∂μ := by
    simp only [expMeasureEReal]
    rw [integral_withDensity_eq_integral_toReal_smul h_density_meas h_density_ae_fin]
    apply integral_congr_ae
    filter_upwards [hY_nn, hU_eq_u] with ω hY_nn_ω hU_eq_ω
    simp only [g, smul_eq_mul]
    split_ifs with hY_pos
    · -- Y ω > 0: g = Y * e^{-u}, density.toReal = e^u
      have hU_eq : U ω = (u ω : EReal) := hU_eq_ω hY_pos
      have h_exp_eq : (U ω).exp = ENNReal.ofReal (exp (u ω)) := by
        rw [hU_eq, EReal.exp_coe]
      rw [h_exp_eq, ENNReal.toReal_ofReal (le_of_lt (exp_pos _))]
      have h_cancel : exp (-u ω) * exp (u ω) = 1 := by
        rw [← exp_add, neg_add_cancel, exp_zero]
      calc exp (u ω) * (Y ω * exp (-u ω))
          = Y ω * (exp (-u ω) * exp (u ω)) := by ring
        _ = Y ω * 1 := by rw [h_cancel]
        _ = Y ω := by ring
    · -- Y ω ≤ 0: since Y ω ≥ 0, Y ω = 0
      have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
      simp [hY_zero]

  -- Step 3: Compute E_ν[g log g] = E_μ[Y log Y] - E_μ[uY]
  have h_int_glogg : ∫ ω, g ω * log (g ω) ∂(expMeasureEReal μ U) =
      ∫ ω, Y ω * log (Y ω) ∂μ - ∫ ω, u ω * Y ω ∂μ := by
    simp only [expMeasureEReal]
    rw [integral_withDensity_eq_integral_toReal_smul h_density_meas h_density_ae_fin]
    have h_eq : ∀ᵐ ω ∂μ, (U ω).exp.toReal • (g ω * log (g ω)) =
        Y ω * log (Y ω) - u ω * Y ω := by
      filter_upwards [hY_nn, hU_eq_u] with ω hY_nn_ω hU_eq_ω
      simp only [g, smul_eq_mul]
      split_ifs with hY_pos
      · -- Y ω > 0: g = Y * e^{-u}, log g = log Y - u
        have hU_eq : U ω = (u ω : EReal) := hU_eq_ω hY_pos
        have h_exp_eq : (U ω).exp = ENNReal.ofReal (exp (u ω)) := by
          rw [hU_eq, EReal.exp_coe]
        rw [h_exp_eq, ENNReal.toReal_ofReal (le_of_lt (exp_pos _))]
        have hlog_g : log (Y ω * exp (-u ω)) = log (Y ω) + log (exp (-u ω)) :=
          log_mul (ne_of_gt hY_pos) (ne_of_gt (exp_pos _))
        rw [hlog_g, log_exp]
        have h_cancel : exp (-u ω) * exp (u ω) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        calc exp (u ω) * (Y ω * exp (-u ω) * (log (Y ω) + -u ω))
            = Y ω * (exp (-u ω) * exp (u ω)) * (log (Y ω) - u ω) := by ring
          _ = Y ω * 1 * (log (Y ω) - u ω) := by rw [h_cancel]
          _ = Y ω * log (Y ω) - u ω * Y ω := by ring
      · -- Y ω ≤ 0: Y ω = 0
        have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    rw [integral_congr_ae h_eq, integral_sub hY_log_int hUY_int]

  -- Step 4: Show entropy of g under ν equals Ent(Y) - E[uY]
  have h_ent_eq : entropy (expMeasureEReal μ U) g = entropy μ Y - ∫ ω, u ω * Y ω ∂μ := by
    unfold entropy
    rw [h_int_g, h_int_glogg]
    ring

  -- Step 5: g is integrable under ν
  have hg_int : Integrable g (expMeasureEReal μ U) := by
    simp only [expMeasureEReal]
    rw [integrable_withDensity_iff_integrable_smul₀' h_density_meas.aemeasurable h_density_ae_fin]
    have h_eq : (fun ω => (U ω).exp.toReal • g ω) =ᵐ[μ] Y := by
      filter_upwards [hY_nn, hU_eq_u] with ω hY_nn_ω hU_eq_ω
      simp only [g, smul_eq_mul]
      split_ifs with hY_pos
      · have hU_eq : U ω = (u ω : EReal) := hU_eq_ω hY_pos
        have h_exp_eq : (U ω).exp = ENNReal.ofReal (exp (u ω)) := by
          rw [hU_eq, EReal.exp_coe]
        rw [h_exp_eq, ENNReal.toReal_ofReal (le_of_lt (exp_pos _))]
        have h_cancel : exp (-u ω) * exp (u ω) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        calc exp (u ω) * (Y ω * exp (-u ω))
            = Y ω * (exp (-u ω) * exp (u ω)) := by ring
          _ = Y ω * 1 := by rw [h_cancel]
          _ = Y ω := by ring
      · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    exact Integrable.congr hY_int h_eq.symm

  -- Step 6: g log g is integrable under ν
  have hglogg_int : Integrable (fun ω => g ω * log (g ω)) (expMeasureEReal μ U) := by
    simp only [expMeasureEReal]
    rw [integrable_withDensity_iff_integrable_smul₀' h_density_meas.aemeasurable h_density_ae_fin]
    have h_eq : (fun ω => (U ω).exp.toReal • (g ω * log (g ω))) =ᵐ[μ]
        (fun ω => Y ω * log (Y ω) - u ω * Y ω) := by
      filter_upwards [hY_nn, hU_eq_u] with ω hY_nn_ω hU_eq_ω
      simp only [g, smul_eq_mul]
      split_ifs with hY_pos
      · have hU_eq : U ω = (u ω : EReal) := hU_eq_ω hY_pos
        have h_exp_eq : (U ω).exp = ENNReal.ofReal (exp (u ω)) := by
          rw [hU_eq, EReal.exp_coe]
        rw [h_exp_eq, ENNReal.toReal_ofReal (le_of_lt (exp_pos _))]
        have hlog_g : log (Y ω * exp (-u ω)) = log (Y ω) + log (exp (-u ω)) :=
          log_mul (ne_of_gt hY_pos) (ne_of_gt (exp_pos _))
        rw [hlog_g, log_exp]
        have h_cancel : exp (-u ω) * exp (u ω) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        calc exp (u ω) * (Y ω * exp (-u ω) * (log (Y ω) + -u ω))
            = Y ω * (exp (-u ω) * exp (u ω)) * (log (Y ω) - u ω) := by ring
          _ = Y ω * 1 * (log (Y ω) - u ω) := by rw [h_cancel]
          _ = Y ω * log (Y ω) - u ω * Y ω := by ring
      · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    exact Integrable.congr (hY_log_int.sub hUY_int) h_eq.symm

  -- Step 7: Apply entropy_nonneg to get Ent_ν[g] ≥ 0
  have h_nonneg := @entropy_nonneg _ _ (expMeasureEReal μ U) hν_prob g hg_nn hg_int hglogg_int

  -- Conclude: Ent_μ[Y] - E_μ[uY] = Ent_ν[g] ≥ 0
  linarith [h_nonneg, h_ent_eq]
end LogSobolev
