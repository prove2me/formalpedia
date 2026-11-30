-- Prove2me | solution 1 for AvramDividend.Classical.scaleFunction_tilted_positive_monotone_of_corrected_exit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-25T13:56:27.098033+00:00
-- url     : https://prove2.me/submissions/583ffd50-4889-489b-989e-0110855c75cb

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Theorems.hex_1c.hex_7b.Thm_AvramDividend_Classical_scaleFunction_tilted_positive_monotone_of_bv
import Theorems.hex_4b.hex_96.Thm_AvramDividend_Classical_unbounded_positive_tilt_of_corrected_exit
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

/-- The corrected killed-exit identity gives positivity and an increasing Esscher tilt. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hExit : ∀ a x : ℝ, 0 < a → 0 ≤ x → x ≤ a →
      twoSidedExitExpectationCorrected X q a x =
        ENNReal.ofReal (W x / W a)) :
    (∀ x : ℝ, 0 < x → 0 < W x) ∧
      ∃ φ : ℝ, 0 < φ ∧
        MonotoneOn (fun x : ℝ => Real.exp (-φ * x) * W x) (Ioi (0 : ℝ)) := by
  by_cases hbv : X.BoundedVariation
  · exact scaleFunction_tilted_positive_monotone_of_bv X hX q hq W hW hbv
  · obtain ⟨hpos, φ, hφ, _, hmono⟩ :=
      unbounded_positive_tilt_of_corrected_exit X q hq W hW hbv hExit
    have ht : MonotoneOn (fun x : ℝ => Real.exp (-φ * x) * W x)
        (Ioi (0 : ℝ)) := by
      simpa only [neg_mul] using hmono
    exact ⟨hpos, φ, hφ, ht⟩
