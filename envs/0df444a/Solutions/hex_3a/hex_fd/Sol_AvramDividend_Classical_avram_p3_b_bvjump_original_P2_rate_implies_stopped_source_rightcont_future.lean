-- Prove2me | solution 1 for AvramDividend.Classical.avram_p3_b_bvjump_original_P2_rate_implies_stopped_source_rightcont_future
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T11:02:18.256057+00:00
-- url     : https://prove2.me/submissions/baccaa25-55e1-415f-9a47-97ee23dde666

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ce.hex_23.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_all_horizon_marked_finite_cells_compensate
import Theorems.hex_b0.hex_27.Thm_AvramDividend_Classical_avram_p3_b_bvjump_finite_cells_force_original_rightcont_future
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0)
    (M : @Measure ((ℝ≥0 × Ω) × ℝ)
      (@Prod.instMeasurableSpace _ _
        (𝓕.rightCont.predictable) (inferInstance : MeasurableSpace ℝ)))
    (hRate : ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (A : Set Ω), MeasurableSet[𝓕 s] A →
      ∀ (B : Set ℝ), MeasurableSet B →
        M ((Ioc s t ×ˢ A) ×ˢ B) =
        P A * ((t - s : ℝ≥0) : ℝ≥0∞) * X.ν B)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμclock : ∀ E : Set (ℝ≥0 × Ω),
      MeasurableSet[𝓕.rightCont.predictable] E →
      μ E = ((((volume : Measure ℝ).restrict
        (Icc 0 (T : ℝ))).map Real.toNNReal).prod P) E)
    (N : @Measure ((ℝ≥0 × Ω) × ℝ)
      (@Prod.instMeasurableSpace _ _
        (𝓕.rightCont.predictable) (inferInstance : MeasurableSpace ℝ)))
    (hN : N = (letI : MeasurableSpace (ℝ≥0 × Ω) :=
      𝓕.rightCont.predictable;
      μ.prod (X.ν.restrict (Iio (0 : ℝ)))))
    (i : ℝ≥0) (A : Set Ω)
    (hA : MeasurableSet[𝓕.rightCont i] A)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (M.restrict {p | p.1.1 ≤ T}) ((Ioi i ×ˢ A) ×ˢ B) =
      N ((Ioi i ×ˢ A) ×ˢ B) := by
  apply avram_p3_b_bvjump_finite_cells_force_original_rightcont_future
    𝓕 (M.restrict {p | p.1.1 ≤ T}) N ?_ i A hA B hB
  intro s t hst A' hA' B' hB'
  exact avram_p3_b_bvjump_original_all_horizon_marked_finite_cells_compensate
    X T M hRate μ hμclock N hN s t hst A' hA' B' hB'
