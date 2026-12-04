-- Prove2me | solution 3 for AvramDividend.Classical.avram_p4_f4_mixed_gaussian_jump_allcap_positive_clock_weighted_budget
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:39:40.355165+00:00
-- url     : https://prove2.me/submissions/e1fe08eb-aec0-43f7-b574-c58092be9590

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_bc.hex_e6.Thm_AvramDividend_Classical_avram_ubv_finite12_positive_clock_initial_measurable
import Theorems.hex_a7.hex_0a.Thm_AvramDividend_Classical_avram_locmoll_condition_on_initial_event
import Theorems.hex_2e.hex_42.Thm_AvramDividend_Classical_avram_p4_f5_original_natural_clock_expected_ennreal_budget
import Theorems.hex_67.hex_56.Thm_AvramDividend_Classical_avram_wave6_06_original_actual_piecewise_discounted_terminal_auto_measurable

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
    (∫⁻ ω in {ω | τ ω ≠ 0}, ENNReal.ofReal (Term ω + Cash ω) ∂P) ≤
      ENNReal.ofReal (w x) * P {ω | τ ω ≠ 0} := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let A : Set Ω := {ω | τ ω ≠ 0}
  change (∫⁻ ω in A, ENNReal.ofReal (Term ω + Cash ω) ∂P) ≤ ENNReal.ofReal (w x) * P A
  by_cases hz : P A = 0
  · simp [Measure.restrict_eq_zero.mpr hz, hz]
  have hA := avram_ubv_finite12_positive_clock_initial_measurable τ hτstop
  obtain ⟨Y, hpath, hcy, hsy, hny, hy⟩ := avram_locmoll_condition_on_initial_event X hX A hA hz
  have hD' : IsAdmissibleLe Y x C D := by
    simpa only [IsAdmissibleLe, IsAdmissible, ruinTime, riskProcess, hpath] using hD
  have hW' : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime Y x D ω then x + Y.X (τ ω) ω - rightLimit D (τ ω) ω else riskProcess Y x D (τ ω) ω := by
    intro ω
    have hr : ruinTime Y x D ω = ruinTime X x D ω := by simp only [ruinTime, riskProcess, hpath]
    split <;> rename_i hbranch
    · rw [hr] at hbranch
      simpa only [if_pos hbranch, hpath] using hW ω
    · rw [hr] at hbranch
      simpa only [if_neg hbranch, riskProcess, hpath] using hW ω
  have hCI : Integrable Cash (ProbabilityTheory.cond P A) := by
    unfold ProbabilityTheory.cond
    apply Integrable.smul_measure
    all_goals first | exact hCashI.restrict | exact ENNReal.inv_ne_top.mpr hz
  have hm := avram_wave6_06_original_actual_piecewise_discounted_terminal_auto_measurable Y x C D hD' w hw_cont hw_neg q τ hτstop W Term hW' hTerm
  have hb := avram_p4_f5_original_natural_clock_expected_ennreal_budget Y hy (by simpa only [SpectrallyNegativeLevy.BoundedVariation, hsy, hny] using hBV) q hq w C hC hw0 hw_cont hw_neg hw_smooth (by simpa only [SpectrallyNegativeLevy.GeneratorIntegrable, SpectrallyNegativeLevy.generator, hcy, hsy, hny] using hw_gen) hw_grad x hx hxc D hD' (by simpa only [ruinTime, riskProcess, hpath] using hw_nonneg) (by simpa only [ruinTime, riskProcess, hpath] using hjump) n hn τ (by simpa only [ruinTime, riskProcess, hpath] using hτeq) hτmeas hτstop W Cash Term hW' (by simpa only [ruinTime, riskProcess, hpath] using hCash) hTerm hm hCI
  simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul] at hb
  calc
    _ = (P A * (P A)⁻¹) * (∫⁻ ω in A, ENNReal.ofReal (Term ω + Cash ω) ∂P) := by rw [ENNReal.mul_inv_cancel hz (measure_ne_top P A), one_mul]
    _ = P A * ((P A)⁻¹ * _) := mul_assoc _ _ _
    _ ≤ P A * ENNReal.ofReal (w x) := by gcongr
    _ = _ := mul_comm _ _
