-- Prove2me | solution 1 for AvramDividend.Classical.avram_a21_original_retained_compensated_negative_band_L1_20261113
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-13T09:30:59.260352+00:00
-- url     : https://prove2.me/submissions/8f7a38e8-9893-49d3-a374-fd6fa2a0ed37

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_66.hex_a1.Def_AvramDividend_Classical_avram_p4_h_gaussian_intrinsic_small_band_compensated
import Theorems.hex_f7.hex_cf.Thm_AvramDividend_Classical_avram_ja21_original_gaussian_core_and_jump_cutoff_measurable
import Theorems.hex_f3.hex_6b.Thm_AvramDividend_Classical_avram_ja21_original_finite_activity_smallband_cutoff_square_integrable
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

/-- Every physically retained compensated band is integrable on the source probability space. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤) :
    ∀ (n : ℕ) (t : ℝ≥0),
      Integrable (fun ω =>
        avram_p4_h_gaussian_intrinsic_small_band_compensated X n t ω) P := by
  intro n t
  let J : Ω → ℝ := fun ω =>
    avram_p4_h_gaussian_intrinsic_small_band_compensated X n t ω
  letI : IsProbabilityMeasure P := X.isProbability
  have hNegMeas : Measurable (fun ω => -J ω) :=
    (avram_ja21_original_gaussian_core_and_jump_cutoff_measurable X n t).2.mono
      (𝓕.le t) le_rfl
  have hJmeas : AEStronglyMeasurable J P := by
    have h := hNegMeas.neg.aestronglyMeasurable (μ := P)
    change AEStronglyMeasurable (fun ω => -(-(J ω))) P at h
    simpa only [neg_neg] using h
  have hJ2 : Integrable (fun ω => (J ω)^2) P :=
    avram_ja21_original_finite_activity_smallband_cutoff_square_integrable
      X hFinite n t
  have hJlp : MemLp J 2 P :=
    (memLp_two_iff_integrable_sq hJmeas).2 hJ2
  exact hJlp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
