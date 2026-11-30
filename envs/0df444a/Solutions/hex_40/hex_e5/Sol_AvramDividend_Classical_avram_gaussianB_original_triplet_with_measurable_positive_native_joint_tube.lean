-- Prove2me | solution 1 for AvramDividend.Classical.avram_gaussianB_original_triplet_with_measurable_positive_native_joint_tube
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-17T23:51:17.492996+00:00
-- url     : https://prove2.me/submissions/ece937cc-464c-4106-a93a-22bb9d99d9a2

import Mathlib.Tactic.NormNum
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_62.hex_aa.Thm_AvramDividend_Classical_avram_gbB132_original_positive_gaussian_standing_witness_with_exact_path
import Theorems.hex_54.hex_a8.Thm_AvramDividend_Classical_avram_gbB30_original_barrier_no_initial_atom_source
import Theorems.hex_2d.hex_5d.Thm_AvramDividend_Classical_avram_gaussianB_canonical_measurable_positive_joint_long_tube
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory AvramDividend.Classical Set
open scoped NNReal ENNReal
noncomputable section
/-- Source-faithful Gaussian triplet, original admissibility and measured joint Brownian tube. -/
theorem solution
    [IsProbabilityMeasure gaussianLimit] :
    ∃ (𝓕 : Filtration ℝ≥0
        (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (Y : SpectrallyNegativeLevy gaussianLimit 𝓕),
      (∀ (t : ℝ≥0) (ω : ℝ≥0 → ℝ),
        Y.X t ω = brownian t ω - brownian 0 ω + 2 * (t : ℝ)) ∧
      Y.c = 2 ∧ Y.σ = 1 ∧ Y.ν = 0 ∧
      Y.Standing ∧ ¬ Y.BoundedVariation ∧
      IsAdmissibleLe Y (1 / 8 : ℝ) (ENNReal.ofReal (1 / 8 : ℝ))
        (barrierStrategy Y (1 / 8 : ℝ) (1 / 8 : ℝ)) ∧
      ∃ E : Set (ℝ≥0 → ℝ),
        MeasurableSet E ∧ 0 < gaussianLimit E ∧
        ∀ ω ∈ E, ∀ s : unitInterval,
          s ≤ (⟨(17 / 16000 : ℝ), by constructor <;> norm_num⟩ : unitInterval) →
          |brownian ⟨s, s.2.1⟩ ω - brownian 0 ω| ≤ (1 / 4000 : ℝ) ∧
          |brownian ⟨s, s.2.1⟩ ω - brownian 0 ω + 2 * (s : ℝ)| ≤
            (1 / 400 : ℝ) := by
  obtain ⟨𝓕, Y, hpath, hc, hσ, hν, hStand, hUBV⟩ :=
    avram_gbB132_original_positive_gaussian_standing_witness_with_exact_path
  obtain ⟨hAdm, _⟩ :=
    avram_gbB30_original_barrier_no_initial_atom_source
      Y (fun u : ℝ => if u < 0 then 0 else 2 * u - 4 * u ^ 2)
      (1 / 8 : ℝ) (1 / 8 : ℝ)
      (by norm_num) (by norm_num) (le_refl _)
  obtain ⟨E, hMeas, hPos, hTube⟩ :=
    avram_gaussianB_canonical_measurable_positive_joint_long_tube
  exact ⟨𝓕, Y, hpath, hc, hσ, hν, hStand, hUBV,
    hAdm, E, hMeas, hPos, hTube⟩
