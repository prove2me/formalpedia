-- Prove2me | solution 1 for P2M_subGaussian_finite_max_bound__0242d9f0bf00
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:30.396972+00:00
-- url     : https://prove2.me/submissions/dd0a5abc-44f2-4f0e-a349-57a14ec422fe

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_99.hex_e5.Thm_ae_eq_zero_of_mgf_le_one
import Theorems.hex_f5.hex_38.Thm_P2M_biSup_eq_sup__of_finset_a11ea021ce68
import Theorems.hex_b9.hex_77.Thm_subGaussian_finite_max_bound

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    (T : Finset A) (hT : 2 ≤ T.card)
    (D : ℝ) (hD : 0 < D) (hdiam : Metric.diam (T : Set A) ≤ D)
    (hX_meas : ∀ t, Measurable (X t))
    (hX_int : ∀ t s : A, Integrable (fun ω => X t ω - X s ω) μ)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ, Integrable (fun ω => exp (l * (X t ω - X s ω))) μ) :
    ∃ C : ℝ, C > 0 ∧ C ≤ sqrt 2 ∧ ∀ t₀ ∈ T,
      μ[fun ω => ⨆ t ∈ T, (X t ω - X t₀ ω)] ≤ C * σ * D * sqrt (log T.card) := by
  use sqrt 2
  refine ⟨sqrt_pos.mpr (by norm_num), le_refl _, ?_⟩
  · intro t₀ ht₀
    set Y : A → Ω → ℝ := fun t ω => X t ω - X t₀ ω with hY_def
    have hT_ne : T.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hT)
    have hY_sg : IsSubGaussianProcess μ Y σ := by
      intro s t l
      simp only [hY_def]
      have h_eq : ∀ ω, (X s ω - X t₀ ω) - (X t ω - X t₀ ω) = X s ω - X t ω := fun ω => by ring
      calc μ[fun ω => exp (l * (Y s ω - Y t ω))]
        _ = μ[fun ω => exp (l * (X s ω - X t ω))] := by
            congr 1; ext ω; simp [hY_def, h_eq]
        _ ≤ exp (l^2 * σ^2 * (dist s t)^2 / 2) := hX s t l
    have hY_center : ∀ ω, Y t₀ ω = 0 := fun ω => by simp [hY_def]
    have hY_meas : ∀ t, Measurable (Y t) := fun t => (hX_meas t).sub (hX_meas t₀)
    have hY_int : ∀ t ∈ T, Integrable (Y t) μ := fun t _ => hX_int t t₀
    have hY_int_exp : ∀ t ∈ T, ∀ l : ℝ, Integrable (fun ω => exp (l * Y t ω)) μ := by
      intro t _ l
      convert hX_int_exp t t₀ l using 1
    by_cases hdiam_zero : Metric.diam (T : Set A) = 0
    · calc ∫ ω, ⨆ t ∈ T, (X t ω - X t₀ ω) ∂μ
        _ ≤ 0 := by
            have h_dist_zero : ∀ t ∈ T, dist t t₀ = 0 := fun t ht => by
              have h1 := Metric.dist_le_diam_of_mem (Finset.finite_toSet T).isBounded ht ht₀
              have h2 : 0 ≤ dist t t₀ := dist_nonneg
              linarith [hdiam_zero]
            have h_Y_zero_ae : ∀ t ∈ T, Y t =ᵐ[μ] (fun _ => 0) := fun t ht => by
              have h_mgf_le_one : ∀ l, μ[fun ω => exp (l * Y t ω)] ≤ 1 := fun l => by
                simp only [hY_def]
                calc μ[fun ω => exp (l * (X t ω - X t₀ ω))]
                  _ ≤ exp (l^2 * σ^2 * (dist t t₀)^2 / 2) := hX t t₀ l
                  _ = 1 := by simp [h_dist_zero t ht]
              have h_int_exp_pos : ∀ l : ℝ, 0 < l → Integrable (fun ω => exp (l * Y t ω)) μ :=
                fun l _ => hY_int_exp t ht l
              have h_int_exp_neg : ∀ l : ℝ, l < 0 → Integrable (fun ω => exp (l * Y t ω)) μ :=
                fun l _ => hY_int_exp t ht l
              exact ae_eq_zero_of_mgf_le_one h_mgf_le_one h_int_exp_pos h_int_exp_neg
            have h_all_ae : ∀ᵐ ω ∂μ, ∀ t ∈ T, Y t ω = 0 := by
              have h_ae_forall : ∀ t ∈ T, ∀ᵐ ω ∂μ, Y t ω = 0 := fun t ht => by
                filter_upwards [h_Y_zero_ae t ht] with ω hω
                exact hω
              exact T.eventually_all.mpr (fun t ht => h_ae_forall t ht)
            -- biSup = sup' for nonempty finite set
            have h_biSup : ∀ ω, ⨆ t ∈ T, (X t ω - X t₀ ω) = T.sup' hT_ne (fun t => X t ω - X t₀ ω) :=
              fun ω => biSup_eq_sup'_of_finset hT_ne _ ⟨t₀, ht₀, by simp only [sub_self, le_refl]⟩
            have h_sup_ae : (fun ω => ⨆ t ∈ T, (X t ω - X t₀ ω)) =ᵐ[μ] (fun _ => 0) := by
              filter_upwards [h_all_ae] with ω h_all
              rw [h_biSup]
              apply le_antisymm
              · apply Finset.sup'_le; intro t ht; simp [hY_def] at h_all; linarith [h_all t ht]
              · exact Finset.le_sup' _ ht₀ |>.trans' (by simp only [sub_self, le_refl])
            have h_eq_zero : ∫ ω, ⨆ t ∈ T, (X t ω - X t₀ ω) ∂μ = 0 := by
              calc ∫ ω, ⨆ t ∈ T, (X t ω - X t₀ ω) ∂μ
                _ = ∫ _, (0 : ℝ) ∂μ := integral_congr_ae h_sup_ae
                _ = 0 := by simp
            linarith
        _ ≤ sqrt 2 * σ * D * sqrt (log T.card) := by positivity
    · have hdiam_pos : 0 < Metric.diam (T : Set A) :=
        lt_of_le_of_ne Metric.diam_nonneg (fun h => hdiam_zero h.symm)
      have h_bound := subGaussian_finite_max_bound hσ hY_sg T hT_ne hT t₀ ht₀
        hY_center hY_meas hY_int hY_int_exp hdiam_pos
      calc ∫ ω, ⨆ t ∈ T, (X t ω - X t₀ ω) ∂μ
        _ = ∫ ω, ⨆ t ∈ T, Y t ω ∂μ := by simp only [hY_def]
        _ ≤ σ * Metric.diam (T : Set A) * sqrt (2 * log T.card) := h_bound
        _ ≤ σ * D * sqrt (2 * log T.card) := by
            apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
            apply mul_le_mul_of_nonneg_left hdiam (le_of_lt hσ)
        _ = sqrt 2 * σ * D * sqrt (log T.card) := by
            rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (log T.card)]
            ring
