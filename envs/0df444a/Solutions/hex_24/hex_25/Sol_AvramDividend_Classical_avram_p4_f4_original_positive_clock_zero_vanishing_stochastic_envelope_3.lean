-- Prove2me | solution 3 for AvramDividend.Classical.avram_p4_f4_original_positive_clock_zero_vanishing_stochastic_envelope
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:42:38.200773+00:00
-- url     : https://prove2.me/submissions/2b2f0aa4-3344-4cfd-8567-d5711c5e1de7

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_1b.hex_46.Thm_AvramDividend_Classical_avram_p4_f4_mixed_gaussian_jump_allcap_positive_clock_weighted_budget
import Theorems.hex_c5.hex_84.Thm_AvramDividend_Classical_avram_jump6_B_event_expected_budget_supports_centered_ae
import Theorems.hex_bc.hex_e6.Thm_AvramDividend_Classical_avram_ubv_finite12_positive_clock_initial_measurable
import Theorems.hex_23.hex_c3.Thm_AvramDividend_Classical_avram_p4_f8_original_exact_clock_zero_reward_le_initial
import Theorems.hex_dc.hex_c8.Thm_AvramDividend_Classical_avram_p4_f6_original_hjb_initial_payoff_nonnegative_at_closed_cap
import Theorems.hex_03.hex_bd.Thm_AvramDividend_Classical_avram_p4_f4_original_finitecap_reward_L1_nonnegative
import Theorems.hex_10.hex_8a.Thm_AvramDividend_Classical_avram_ubv_top9_original_topcap_terminal_cash_nonnegative
import Theorems.hex_ab.hex_44.Thm_AvramDividend_Classical_avram_p4_f5_original_real_stopped_payoff_integrability_and_mean_budget

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermMeas : AEStronglyMeasurable Term P)
    (hCashI : Integrable Cash P) :
    ∃ M : Ω → ℝ,
      Integrable Term P ∧ Integrable M P ∧
      (∫ ω, M ω ∂P) = 0 ∧
      (∀ᵐ ω ∂P, τ ω = 0 → M ω = 0) ∧
      (∀ᵐ ω ∂P, Term ω + Cash ω ≤ w x + M ω) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let A : Set Ω := {ω | τ ω ≠ 0}
  let F : Ω → ℝ := fun ω => Term ω + Cash ω
  have hI : Integrable F P := (avram_p4_f5_original_real_stopped_payoff_integrability_and_mean_budget X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hTermMeas hCashI).1
  have hb := avram_p4_f6_original_hjb_initial_payoff_nonnegative_at_closed_cap C hC w hw0 hw_cont hw_smooth hw_grad x hx hxc
  have hpos : ∀ᵐ ω ∂P, 0 ≤ F ω := by
    by_cases htop : C = ⊤
    · exact Filter.Eventually.of_forall (avram_ubv_top9_original_topcap_terminal_cash_nonnegative X q x w C htop hw0 hw_cont hw_neg hw_smooth hw_grad D τ W Cash Term hCash hTerm)
    · exact (avram_p4_f4_original_finitecap_reward_L1_nonnegative X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hTermMeas hCashI htop).2.2
  have hbudget : (∫ ω in A, F ω ∂P) ≤ w x * (P A).toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb ENNReal.toReal_nonneg)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hI.restrict (ae_restrict_of_ae hpos), ENNReal.ofReal_mul hb, ENNReal.ofReal_toReal (measure_ne_top P A)]
    exact avram_p4_f4_mixed_gaussian_jump_allcap_positive_clock_weighted_budget X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hTermMeas hCashI
  have hA : MeasurableSet A := (𝓕.rightCont.le 0) _ (avram_ubv_finite12_positive_clock_initial_measurable τ hτstop)
  obtain ⟨M, hMI, hMmean, hMz, hMpos⟩ := avram_jump6_B_event_expected_budget_supports_centered_ae A hA F hI (w x) hbudget
  have hTermI : Integrable Term P := (hI.sub hCashI).congr (Filter.Eventually.of_forall (fun ω => by change Term ω + Cash ω - Cash ω = Term ω; ring))
  have hzero := avram_p4_f8_original_exact_clock_zero_reward_le_initial X x q w C D hD hjump (fun _ => τ) (fun _ => F) (by intro k ω; change Term ω + Cash ω = _; rw [hTerm ω, hW ω, hCash ω]) 0
  refine ⟨M, hTermI, hMI, hMmean, ?_, ?_⟩
  · filter_upwards [hMz] with ω hm
    intro hz
    exact hm (by simpa [A, hz])
  · filter_upwards [hMz, hMpos] with ω hm hp
    by_cases hz : τ ω = 0
    · rw [hm (by simpa [A, hz]), add_zero]
      exact hzero ω hz
    · exact hp hz
