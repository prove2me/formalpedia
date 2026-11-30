-- Prove2me | solution 1 for AvramDividend.Classical.gaussian_vcstar_global_C2_of_corrected_exit_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-25T09:37:15.14838+00:00
-- url     : https://prove2.me/submissions/b5ee1243-49d9-4235-bac5-35e475fff55d

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Theorems.hex_c4.hex_bc.Thm_AvramDividend_Classical_gaussian_tilt_monotone_of_corrected_exit_identity
import Theorems.hex_b6.hex_f4.Thm_AvramDividend_Classical_vcstar_global_C2_gaussian_of_positive_tilt
import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

/-- Gaussian global C2 barrier regularity from the corrected killed-exit identity. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hc : cstar W < ⊤) (hcpos : 0 < cstar W)
    (hσ : 0 < X.σ)
    (hExit : ∀ a x : ℝ, 0 < a → 0 < x → x ≤ a →
      twoSidedExitExpectationCorrected X q a x =
        ENNReal.ofReal (W x / W a)) :
    ContDiffOn ℝ 2 (vcstar W) (Ioi (0 : ℝ)) := by
  obtain ⟨φ, hφ, _, hmono⟩ :=
    gaussian_tilt_monotone_of_corrected_exit_identity X q hq W hW hσ hExit
  have hcreal : 0 < (cstar W).toReal :=
    ENNReal.toReal_pos (ne_of_gt hcpos) (ne_of_lt hc)
  exact vcstar_global_C2_gaussian_of_positive_tilt X hX q hq W hW
    hcreal hσ ⟨φ, hφ, hmono⟩
