-- Prove2me | solution 1 for expected_max_subGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:11.072069+00:00
-- url     : https://prove2.me/submissions/d0d2b957-ad42-4296-8dac-aa249dd1ca1e

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Theorems.hex_a0.hex_50.Thm_SLT_MeasureInfrastructure_exp_mul_sup_prime_le_sum
import Theorems.hex_ea.hex_9a.Thm_P2M_abs_sup__le_sum_dbe2e7ef27ea
import Theorems.hex_c9.hex_b3.Thm_mean_le_log_mgf

set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
theorem _root_.solution {ι : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    {s : Finset ι} (hs : s.Nonempty) (hs_card : 2 ≤ s.card)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_int_basic : ∀ i ∈ s, Integrable (X i) μ)
    (hX_sgb : ∀ i ∈ s, ∀ t, ProbabilityTheory.cgf (X i) μ t ≤ t^2 * σ^2 / 2)
    (hX_int_exp : ∀ i ∈ s, ∀ t, Integrable (fun ω => exp (t * X i ω)) μ) :
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤ σ * sqrt (2 * log s.card) := by
  -- Setup: n = |s|, t_opt = √(2 log n) / σ
  set n := s.card with hn_def
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hs_card
  have hn_ge2 : 2 ≤ n := hs_card
  have hlogn_pos : 0 < log n := log_pos (by exact_mod_cast hn_ge2)
  set t_opt := sqrt (2 * log n) / σ with ht_def
  have ht_pos : 0 < t_opt := div_pos (sqrt_pos.mpr (by positivity)) hσ

  -- Algebraic identity: (1/t_opt) * (log n + t_opt²σ²/2) = σ√(2 log n)
  have h_algebra : (1/t_opt) * (log n + t_opt^2 * σ^2 / 2) = σ * sqrt (2 * log n) := by
    rw [ht_def]
    have h1 : (sqrt (2 * log n) / σ)^2 = (2 * log n) / σ^2 := by
      rw [div_pow, sq_sqrt (by positivity : 0 ≤ 2 * log n)]
    calc (1 / (sqrt (2 * log n) / σ)) * (log n + (sqrt (2 * log n) / σ)^2 * σ^2 / 2)
      _ = (σ / sqrt (2 * log n)) * (log n + (2 * log n) / σ^2 * σ^2 / 2) := by rw [one_div, inv_div, h1]
      _ = (σ / sqrt (2 * log n)) * (log n + log n) := by
          congr 1
          field_simp
      _ = (σ / sqrt (2 * log n)) * (2 * log n) := by ring
      _ = σ * (2 * log n / sqrt (2 * log n)) := by ring
      _ = σ * sqrt (2 * log n) := by
          congr 1
          have h2logn_pos : 0 < 2 * log n := by positivity
          have h2logn_nonneg : 0 ≤ 2 * log n := le_of_lt h2logn_pos
          rw [div_eq_iff (sqrt_ne_zero'.mpr h2logn_pos)]
          exact (mul_self_sqrt h2logn_nonneg).symm

  -- Step 1: Integrability of sup'
  have hsup_int : Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ := by
    refine Integrable.mono (integrable_finsetSum s (fun i hi => (hX_int_basic i hi).abs)) ?_ ?_
    · convert (Finset.measurable_sup' hs (fun i hi => hX_meas i hi)).aestronglyMeasurable using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      have h_sum_nonneg : 0 ≤ ∑ i ∈ s, |X i ω| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      rw [abs_of_nonneg h_sum_nonneg]
      convert abs_sup'_le_sum hs (fun i => X i ω) using 2

  -- Step 2: MGF bound E[exp(t·Xᵢ)] ≤ exp(t²σ²/2)
  have hMGF_bound : ∀ i ∈ s, ∫ ω, exp (t_opt * X i ω) ∂μ ≤ exp (t_opt^2 * σ^2 / 2) := by
    intro i hi
    have hcgf := hX_sgb i hi t_opt
    unfold ProbabilityTheory.cgf at hcgf
    have h_exp_bound := exp_le_exp.mpr hcgf
    unfold ProbabilityTheory.mgf at h_exp_bound
    simp only [exp_log (integral_exp_pos (hX_int_exp i hi t_opt))] at h_exp_bound
    exact h_exp_bound

  -- Step 3: Sum bound via soft-max
  have hsum_int : Integrable (fun ω => ∑ i ∈ s, exp (t_opt * X i ω)) μ :=
    integrable_finsetSum s (fun i hi => hX_int_exp i hi t_opt)

  have hsup_exp_bound : ∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ ≤
      n * exp (t_opt^2 * σ^2 / 2) := by
    calc ∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ
      _ ≤ ∫ ω, ∑ i ∈ s, exp (t_opt * X i ω) ∂μ := by
          apply integral_mono_of_nonneg
          · exact ae_of_all μ (fun ω => (exp_pos _).le)
          · exact hsum_int
          · exact ae_of_all μ (fun ω => exp_mul_sup'_le_sum hs (fun i => X i ω) t_opt)
      _ = ∑ i ∈ s, ∫ ω, exp (t_opt * X i ω) ∂μ := integral_finsetSum s (fun i hi => hX_int_exp i hi t_opt)
      _ ≤ ∑ i ∈ s, exp (t_opt^2 * σ^2 / 2) := Finset.sum_le_sum (fun i hi => hMGF_bound i hi)
      _ = n * exp (t_opt^2 * σ^2 / 2) := by simp [Finset.sum_const, hn_def]

  -- Step 4: Integrability of exp(t·sup')
  have hsup_exp_int : Integrable (fun ω => exp (t_opt * s.sup' hs (fun i => X i ω))) μ := by
    apply Integrable.mono' hsum_int
    · apply Measurable.aestronglyMeasurable
      apply Measurable.exp
      apply Measurable.const_mul
      convert Finset.measurable_sup' hs (fun i hi => hX_meas i hi) using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      rw [abs_of_pos (exp_pos _)]
      exact exp_mul_sup'_le_sum hs (fun i => X i ω) t_opt

  have hsup_exp_pos : 0 < ∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ :=
    integral_exp_pos hsup_exp_int

  have h_MGF_chain := mean_le_log_mgf hsup_int ht_pos hsup_exp_int

  -- Step 5: Log bound
  have hlog_bound : log (∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ) ≤
      log n + t_opt^2 * σ^2 / 2 := by
    calc log (∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ)
      _ ≤ log (n * exp (t_opt^2 * σ^2 / 2)) := log_le_log hsup_exp_pos hsup_exp_bound
      _ = log n + log (exp (t_opt^2 * σ^2 / 2)) := by
          rw [log_mul (by exact_mod_cast hn_pos.ne') (exp_pos _).ne']
      _ = log n + t_opt^2 * σ^2 / 2 := by rw [log_exp]

  -- Step 6: Combine to get the final bound
  calc ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
    _ ≤ (1/t_opt) * log (∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ) := h_MGF_chain
    _ ≤ (1/t_opt) * (log n + t_opt^2 * σ^2 / 2) := by
        apply mul_le_mul_of_nonneg_left hlog_bound
        exact le_of_lt (one_div_pos.mpr ht_pos)
    _ = σ * sqrt (2 * log n) := h_algebra
