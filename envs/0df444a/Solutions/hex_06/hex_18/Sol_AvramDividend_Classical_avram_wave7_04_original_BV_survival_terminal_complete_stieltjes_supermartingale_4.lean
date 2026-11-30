-- Prove2me | solution 4 for AvramDividend.Classical.avram_wave7_04_original_BV_survival_terminal_complete_stieltjes_supermartingale
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-10T22:35:05.571862+00:00
-- url     : https://prove2.me/submissions/a6d6e91f-abe8-4bca-b715-680ade33332d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_2b.hex_b9.Thm_AvramDividend_Classical_avram_wave8_04_original_BV_positive_horizon_full_stieltjes_expected_budget
import Theorems.hex_9e.hex_61.Thm_AvramDividend_Classical_avram_wave8_04_original_BV_zero_horizon_full_stieltjes_supermartingale
import Theorems.hex_e5.hex_3a.Thm_AvramDividend_Classical_avram_wave8_04_original_BV_full_cash_and_survival_terminal_L1

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) :
    let S : ℝ≥0 := ⟨T,hT⟩
    let Term : Ω → ℝ := fun ω =>
      if (S : ℝ≥0∞) < ruinTime X x D ω then
        max 0 (Real.exp (-(q * T)) *
          w (x + X.X S ω - rightLimit D S ω))
      else 0
    Integrable Term P ∧
      (∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal ∂P) +
        (∫ ω, Term ω ∂P) ≤ w x := by
  let S : ℝ≥0 := ⟨T, hT⟩
  let Term : Ω → ℝ := fun ω =>
    if (S : ℝ≥0∞) < ruinTime X x D ω then
      max 0 (Real.exp (-(q * T)) *
        w (x + X.X S ω - rightLimit D S ω))
    else 0
  have hTerm : Integrable Term P :=
    (avram_wave8_04_original_BV_full_cash_and_survival_terminal_L1
      X hBV q w hw_cont hw_neg x C D hD T hT).2
  refine ⟨hTerm, ?_⟩
  by_cases hpos : 0 < T
  · simpa only [Term, S] using
      (avram_wave8_04_original_BV_positive_horizon_full_stieltjes_expected_budget
        X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen
        hw_grad x hx hxc D hD hw_nonneg hjump T hT hpos)
  · have hzero : T = 0 := le_antisymm (le_of_not_gt hpos) hT
    subst T
    have hzeroBudget :=
      (avram_wave8_04_original_BV_zero_horizon_full_stieltjes_supermartingale
        X hBV q w C hC hw_cont hw0 hw_neg hw_smooth
        hw_grad x hxc D hD hjump).2
    have hSzero : S = 0 := by
      apply Subtype.ext
      rfl
    have hTermEq : Term = (fun ω =>
        if (0 : ℝ≥0∞) < ruinTime X x D ω then
          max 0 (w (x - rightLimit D 0 ω)) else 0) := by
      funext ω
      change (if (S : ℝ≥0∞) < ruinTime X x D ω then
        max 0 (Real.exp (-(q * (0 : ℝ))) *
          w (x + X.X S ω - rightLimit D S ω)) else 0) = _
      rw [hSzero]
      simp [X.X_zero]
    let Cash0 : ℝ :=
      ∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal ∂P
    have hIntegralEq :
        (∫ ω, Term ω ∂P) =
        (∫ ω, (if (0 : ℝ≥0∞) < ruinTime X x D ω then
          max 0 (w (x - rightLimit D 0 ω)) else 0) ∂P) :=
      congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P) hTermEq
    have hSumEq := congrArg (fun y : ℝ => Cash0 + y) hIntegralEq
    calc
      Cash0 + (∫ ω, Term ω ∂P) =
          Cash0 + (∫ ω, (if (0 : ℝ≥0∞) < ruinTime X x D ω then
            max 0 (w (x - rightLimit D 0 ω)) else 0) ∂P) := hSumEq
      _ ≤ w x := hzeroBudget
