-- Prove2me | solution 1 for AvramDividend.Classical.avram_a06_bv_unrestricted_cap_bound_universal_refuted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T18:10:03.194888+00:00
-- url     : https://prove2.me/submissions/9677bd4e-618a-490d-896d-103a1693695f

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_f2.hex_8d.Thm_AvramDividend_Classical_avram_a06_bv_stochastic_core_universal_refuted
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
universe u


theorem solution :
    ¬ (∀     {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (T : ℝ) (hT : 0 ≤ T) ,
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) ) := by
  intro h
  apply avram_a06_bv_stochastic_core_universal_refuted
  intro Ω mΩ P 𝓕 X hX hBV q hq w C hw_cont hw_neg hw_smooth hw_gen
    hw_grad x hxc D hD hw_nonneg hjump T hT
  exact h X hX hBV q hq w C hw_cont hw_neg hw_smooth hw_gen
    hw_grad x D hD hw_nonneg T hT
