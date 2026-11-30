-- Prove2me | solution 1 for AvramDividend.Classical.avram_a06_bv_stochastic_core_typezero_refuted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-11T22:15:55.166507+00:00
-- url     : https://prove2.me/submissions/c070fcb7-2243-4d11-99a2-f6ab55f4439a

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_32.hex_81.Thm_AvramDividend_Classical_avram_a06_bv_finite_activity_standing_source_exists
import Theorems.hex_69.hex_6c.Thm_AvramDividend_Classical_avram_a06_bv_original_assumptions_counterexample
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- The exact universally quantified A06 target is contradicted by a zero-cap source. -/
theorem solution :
    ¬ (∀ {Ω : Type} [mΩ : MeasurableSpace Ω]
      {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
      (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
      (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
      (w : ℝ → ℝ) (C : ℝ≥0∞)
      (hw_cont : ContinuousOn w (Ici 0))
      (hw_neg : ∀ y < 0, w y = 0)
      (hw_smooth : ContDiffOn ℝ 1 w
        {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
      (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
        X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
      (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
      (x : ℝ) (hxc : ENNReal.ofReal x ≤ C)
      (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
      (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
        (t : ℝ≥0∞) < ruinTime X x D ω →
        0 ≤ w (riskProcess X x D t ω))
      (hjump : ∀ ω (t : ℝ≥0),
        (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
        rightLimit D t ω - D t ω ≤
          w (riskProcess X x D t ω) -
            w (riskProcess X x D t ω -
              (rightLimit D t ω - D t ω)))
      (T : ℝ) (hT : 0 ≤ T),
      (∫⁻ ω, ∫⁻ t in
        paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω) ∂P) ≤ ENNReal.ofReal (w x)) := by
  intro hClaim
  obtain ⟨P, 𝓕, X, hStanding, hBV, hFinite⟩ :=
    AvramDividend.Classical.avram_a06_bv_finite_activity_standing_source_exists
  obtain ⟨w, C, x, D, T, hwc, hwn, hws, hwg, hwd,
      hxc, hD, hwnonneg, hjump, hT, hViolation⟩ :=
    AvramDividend.Classical.avram_a06_bv_original_assumptions_counterexample
      X hStanding hBV hFinite (1 : ℝ) (by norm_num)
  apply hViolation
  exact (@hClaim ((ℕ → ℝ) × (ℕ → ℝ)) inferInstance P 𝓕
    X hStanding hBV (1 : ℝ) (by norm_num) w C
    hwc hwn hws hwg hwd x hxc D hD hwnonneg hjump T hT)
