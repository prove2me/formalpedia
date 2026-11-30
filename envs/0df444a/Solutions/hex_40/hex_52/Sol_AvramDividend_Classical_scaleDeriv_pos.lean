-- Prove2me | solution 1 for AvramDividend.Classical.scaleDeriv_pos
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-06T22:56:25.077306+00:00
-- url     : https://prove2.me/submissions/15aecb96-6a43-4d42-8340-af57b2346e00

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_6b.hex_0b.Thm_AvramDividend_Classical_scaleFunction_contDiff_one
import Theorems.hex_8d.hex_72.Thm_AvramDividend_Classical_scaleFunction_tilted_positive_monotone
import Theorems.hex_39.hex_6f.Thm_AvramDividend_Classical_scaleDeriv_pos_of_tilted_positive_monotone

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Positive derivative of the canonical scale function, reduced to the
regularity and Esscher-normalised positivity theorems. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∀ x : ℝ, 0 < x → 0 < deriv W x := by
  classical
  have hreg : ContDiffOn ℝ 1 W (Ioi 0) :=
    scaleFunction_contDiff_one X hX q hq W hW
  have hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x := by
    intro x hx
    exact (hreg.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)
  obtain ⟨hpos, φ, hφ, hg⟩ :=
    scaleFunction_tilted_positive_monotone X hX q hq W hW
  exact scaleDeriv_pos_of_tilted_positive_monotone X hX q hq W hW
    hpos hdiff ⟨φ, hφ, hg⟩
