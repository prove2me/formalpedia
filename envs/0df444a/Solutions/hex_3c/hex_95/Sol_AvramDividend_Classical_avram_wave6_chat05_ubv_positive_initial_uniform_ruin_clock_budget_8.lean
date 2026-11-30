-- Prove2me | solution 8 for AvramDividend.Classical.avram_wave6_chat05_ubv_positive_initial_uniform_ruin_clock_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:54:24.342054+00:00
-- url     : https://prove2.me/submissions/e3878532-a2f0-4850-89ce-4362c3d4b81e

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_42.hex_9e.Thm_AvramDividend_Classical_admissible_cap_truncated_ubv_stochastic_core_corrected
import Theorems.hex_15.hex_37.Thm_AvramDividend_Classical_paymentTimes_min_ofReal_subset_inter_horizon
open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical


set_option autoImplicit false
/-- Restrict the proved A07 cash budget to the requested horizon. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0)
    (hw_cont : ContinuousOn w (Ici 0))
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
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ n : ℕ,
      (∫⁻ ω, ∫⁻ t in paymentTimes (min (ruinTime X x D ω) (n : ℝ≥0∞)) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
        ENNReal.ofReal (w x) := by
  intro n
  refine le_trans ?_ (admissible_cap_truncated_ubv_stochastic_core_corrected X hX hBV q hq w C hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hxc D hD hw_nonneg hjump T hT)
  apply lintegral_mono
  intro ω
  apply lintegral_mono_set
  intro t ht
  have hs := paymentTimes_min_ofReal_subset_inter_horizon
    (ruinTime X x D ω) (n : ℝ) (by positivity)
  have hs' : paymentTimes (min (ruinTime X x D ω) (n : ℝ≥0∞)) ⊆
      paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ) := by
    simpa using hs
  exact ⟨(hs' ht.1).1, ht.2⟩
