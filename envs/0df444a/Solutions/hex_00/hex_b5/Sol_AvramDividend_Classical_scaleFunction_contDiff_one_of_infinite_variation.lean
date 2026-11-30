-- Prove2me | solution 1 for AvramDividend.Classical.scaleFunction_contDiff_one_of_infinite_variation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-07T22:41:32.530604+00:00
-- url     : https://prove2.me/submissions/f0c7d637-9734-413d-933b-23c3e7ec7409

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_cd.hex_61.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_infinite_variation_without_standing

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hvar : ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂X.ν = ⊤) :
    ContDiffOn ℝ 1 W (Ioi 0) := by
  exact AvramDividend.Classical.scaleFunction_contDiff_one_infinite_variation_without_standing
    X q hq W hW hvar
