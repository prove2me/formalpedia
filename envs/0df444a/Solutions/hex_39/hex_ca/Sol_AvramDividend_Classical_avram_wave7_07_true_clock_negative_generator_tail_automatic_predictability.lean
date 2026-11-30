-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_07_true_clock_negative_generator_tail_automatic_predictability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T13:46:32.547723+00:00
-- url     : https://prove2.me/submissions/1a6eaecf-0c04-4f72-b0a1-1d7474e55bcf

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_ee.hex_ef.Thm_AvramDividend_Classical_avram_wave6_04_actual_bounded_predictable_weight_generator_negative_tails_on_true_clock
import Theorems.hex_79.hex_c8.Thm_AvramDividend_Classical_avram_wave7_07_original_generator_signed_negative_mark_cutoff_predictable

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Automatic predictability supplies the missing hypotheses of the exact
source-clock nonlinear generator negative-mark tail theorem. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (T : ℝ≥0)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμclock : ∀ A : Set (ℝ≥0 × Ω),
      MeasurableSet[𝓕.rightCont.predictable] A →
      μ A =
        ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map
          Real.toNNReal).prod P) A)
    (B : ℕ → Set ℝ)
    (hBm : ∀ n, MeasurableSet (B n))
    (hBneg : ∀ n, B n ⊆ Iio (0 : ℝ))
    (hBanti : Antitone B) (hBempty : (⋂ n, B n) = ∅)
    (ρ : ℝ≥0 × Ω → ℝ)
    (hρm : Measurable[𝓕.rightCont.predictable] ρ)
    (hρ : ∀ p, 0 ≤ ρ p ∧ ρ p ≤ 1) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    Tendsto (fun n : ℕ => ∫⁻ p : ℝ≥0 × Ω,
      ‖ρ p * (∫ z in B n, JG (p,z) ∂X.ν)‖ₑ ∂μ)
      atTop (𝓝 0) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro Y JG
  have hMeas (n : ℕ) :
      Measurable[𝓕.rightCont.predictable]
        (fun p : ℝ≥0 × Ω => ρ p *
          (∫ z in B n, JG (p,z) ∂X.ν)) := by
    have hCut :=
      avram_wave7_07_original_generator_signed_negative_mark_cutoff_predictable
        X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
        (B n) (hBm n) (hBneg n)
    exact hρm.mul hCut
  have hTail :=
    avram_wave6_04_actual_bounded_predictable_weight_generator_negative_tails_on_true_clock
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
      T μ hμclock B hBm hBneg hBanti hBempty ρ hρm hρ
  exact hTail hMeas
