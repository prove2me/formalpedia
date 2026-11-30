-- Prove2me | solution 1 for AvramDividend.Classical.avram_ubv_top9_original_any_clock_uniform_prefix_reduction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-07T10:59:16.208856+00:00
-- url     : https://prove2.me/submissions/63909c7a-6cf0-4890-b54b-082334dbad0d

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_90.hex_b2.Thm_AvramDividend_Classical_avram_ubv_top9_original_uniform_prefix_upcross_reserve_envelope
import Theorems.hex_06.hex_0f.Thm_AvramDividend_Classical_avram_ubv_top9_compact_original_reward_L1_nonnegative
import Theorems.hex_9c.hex_e7.Thm_AvramDividend_Classical_avram_ubv_top9_original_upcross_fatou_budget_transfer
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
/-- Construct bounded upcross clocks and pass true source rewards through Fatou. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : ¬ X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hCtop : C = ⊤)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ≥0) (ρ : Ω → ℝ≥0)
    (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0))) (hρle : ∀ ω, ρ ω ≤ T)
    (hCashρI : Integrable (fun ω =>
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (ρ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal) P)
    (F : Ω → ℝ)
    (hFsource : ∀ ω, F ω =
      Real.exp (-(q * (ρ ω : ℝ))) *
        w (if ρ ω = 0 ∨ (ρ ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (ρ ω) ω - rightLimit D (ρ ω) ω
          else riskProcess X x D (ρ ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (ρ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hLocalBudget : ∀ (κ : ℕ → Ω → ℝ≥0)
      (hκstop : ∀ j, IsStoppingTime 𝓕.rightCont
        (fun ω => (κ j ω : WithTop ℝ≥0)))
      (hκle : ∀ j ω, κ j ω ≤ ρ ω)
      (hκprefix : ∀ j ω (t : ℝ≥0), t ≤ κ j ω → X.X t ω ≤ (j : ℝ) + 1)
      (H : ℕ → Ω → ℝ),
      (∀ j ω, H j ω =
        Real.exp (-(q * (κ j ω : ℝ))) *
          w (if κ j ω = 0 ∨ (κ j ω : ℝ≥0∞) < ruinTime X x D ω then
              x + X.X (κ j ω) ω - rightLimit D (κ j ω) ω
            else riskProcess X x D (κ j ω) ω) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (κ j ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal) →
      ∀ j, (∫ ω, H j ω ∂P) ≤ w x) :
    (∫ ω, F ω ∂P) ≤ w x := by
  classical
  obtain ⟨κ, hκstop, hκle, hκfull, hEventually⟩ :=
    avram_ubv_top9_original_uniform_prefix_upcross_reserve_envelope
      X x D hD.1.1 T ρ hρstop hρle
  have hκprefix : ∀ j ω (t : ℝ≥0), t ≤ κ j ω →
      X.X t ω ≤ (j : ℝ) + 1 := by
    intro j ω t ht; exact (hκfull j ω t ht).1
  have hκbound : ∀ j ω, X.X (κ j ω) ω ≤ (j : ℝ) + 1 := fun j ω => hκprefix j ω (κ j ω) le_rfl
  let H : ℕ → Ω → ℝ := fun j ω =>
    Real.exp (-(q * (κ j ω : ℝ))) *
      w (if κ j ω = 0 ∨ (κ j ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (κ j ω) ω - rightLimit D (κ j ω) ω
      else riskProcess X x D (κ j ω) ω) +
    (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (κ j ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal
  have hHsource : ∀ j ω, H j ω =
      Real.exp (-(q * (κ j ω : ℝ))) *
        w (if κ j ω = 0 ∨ (κ j ω : ℝ≥0∞) < ruinTime X x D ω then
          x + X.X (κ j ω) ω - rightLimit D (κ j ω) ω
        else riskProcess X x D (κ j ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (κ j ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal :=
    fun _ _ => rfl
  have hHI : ∀ j, Integrable (H j) P := fun j =>
    (avram_ubv_top9_compact_original_reward_L1_nonnegative
      X hBV q (le_of_lt hq) w C hC hw0 hw_cont hw_neg hw_smooth hw_grad
      x hxc D hD ρ hCashρI κ hκstop hκle hκbound H hHsource j).1
  exact avram_ubv_top9_original_upcross_fatou_budget_transfer
    X hBV w C hC hCtop hw0 hw_cont hw_neg hw_smooth hw_grad
    x hxc D hD q ρ hρstop F hFsource κ hκstop H hHsource
    hHI hEventually (hLocalBudget κ hκstop hκle hκprefix H hHsource)
