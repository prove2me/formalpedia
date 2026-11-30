-- Prove2me | solution 2 for AvramDividend.Classical.barrier_zero_boundary_value_package
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-24T15:48:29.231412+00:00
-- url     : https://prove2.me/submissions/087e1a33-fe81-46c4-91da-371171899547

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_86.hex_1b.Thm_AvramDividend_Classical_barrierValue_nonnegative_for_nonnegative_capital
import Theorems.hex_c2.hex_92.Thm_AvramDividend_Classical_barrierStrategy_zero_boundary_value_identity

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    0 ≤ barrierValue W 0 0 ∧
      dividendValue X q 0 (barrierStrategy X 0 0) =
        ENNReal.ofReal (barrierValue W 0 0) := by
  -- Zero-boundary package: nonnegativity is the Proved barrierValue bound at
  -- (0, 0); the value identity is the zero-boundary sketch c2921c8c (14562).
  -- Principal lemma: barrierStrategy_zero_boundary_value_identity (sketch).
  -- Exact unresolved identity: zero-reflectedSupValue_eq_barrierValue (behind
  -- the c2921c8c sketch).
  constructor
  · exact AvramDividend.Classical.barrierValue_nonnegative_for_nonnegative_capital
      X hX q hq W hW 0 0 (le_refl 0) (le_refl 0)
  · exact AvramDividend.Classical.barrierStrategy_zero_boundary_value_identity
      X hX q hq W hW
