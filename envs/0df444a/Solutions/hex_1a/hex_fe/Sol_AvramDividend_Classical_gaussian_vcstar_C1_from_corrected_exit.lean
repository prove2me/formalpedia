-- Prove2me | solution 1 for AvramDividend.Classical.gaussian_vcstar_C1_from_corrected_exit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-24T09:02:46.403163+00:00
-- url     : https://prove2.me/submissions/058f545a-f07a-4a0b-a00e-5c68e2d790b3

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Theorems.hex_67.hex_60.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_gaussian_without_standing
import Theorems.hex_c4.hex_bc.Thm_AvramDividend_Classical_gaussian_tilt_monotone_of_corrected_exit_identity
import Theorems.hex_3e.hex_15.Thm_AvramDividend_Classical_vcstar_C1_of_scale_C1_tilt
import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P ℱ) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hcpos : 0 < (cstar W).toReal) (hσ : 0 < X.σ)
    (hExit : ∀ a x : ℝ, 0 < a → 0 < x → x ≤ a →
      twoSidedExitExpectationCorrected X q a x =
        ENNReal.ofReal (W x / W a)) :
    ContDiffOn ℝ 1 (vcstar W) (Ioi (0 : ℝ)) := by
  have hC1 : ContDiffOn ℝ 1 W (Ioi 0) :=
    scaleFunction_contDiff_one_gaussian_without_standing
      X q hq W hW hσ
  obtain ⟨φ, hφ, hroot, htilt⟩ :=
    gaussian_tilt_monotone_of_corrected_exit_identity
      X q hq W hW hσ hExit
  exact vcstar_C1_of_scale_C1_tilt
    X hX q hq W hW hcpos hC1 ⟨φ, hφ, htilt⟩
