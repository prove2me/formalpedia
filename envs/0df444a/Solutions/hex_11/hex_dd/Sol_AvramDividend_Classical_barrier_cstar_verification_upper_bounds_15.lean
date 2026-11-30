-- Prove2me | solution 15 for AvramDividend.Classical.barrier_cstar_verification_upper_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T18:21:53.5215+00:00
-- url     : https://prove2.me/submissions/e137df9d-3393-4a33-9658-ece03dbef5f6

import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_b5.hex_3c.Thm_AvramDividend_Classical_barrier_cstar_capped_value_upper_bound
import Theorems.hex_be.hex_c1.Thm_AvramDividend_Classical_vcstar_unrestricted_upper_bound_of_generator

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Assemble the two original-process verification inequalities. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hc : cstar W < ⊤)
    (h_smooth : 0 < X.σ ∨ X.BoundedVariation ∨
      ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) :
    (∀ x : ℝ, 0 ≤ x →
      valueFunctionLe X q (cstar W) x ≤ ENNReal.ofReal (vcstar W x)) ∧
    ((∀ y : ℝ, (cstar W).toReal < y →
       X.GeneratorIntegrable (vcstar W) y ∧
         X.generator (vcstar W) y - q * vcstar W y ≤ 0) →
      ∀ x : ℝ, 0 ≤ x →
        valueFunction X q x ≤ ENNReal.ofReal (vcstar W x)) := by
  constructor
  · exact barrier_cstar_capped_value_upper_bound
      X hX q hq W hW hc h_smooth
  · intro hgen
    exact vcstar_unrestricted_upper_bound_of_generator
      X hX q hq W hW hc h_smooth hgen
