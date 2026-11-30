-- Prove2me | solution 1 for levy_foundations_compoundPoissonCharFunEqTripleExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-07T11:13:30.543406+00:00
-- url     : https://prove2.me/submissions/ad6d0dd0-553c-438d-b8c2-6a92e6e56dd3

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Definitions.hex_bd.hex_e1.Def_levy_foundations_isLevyMeasure
import Definitions.hex_84.hex_12.Def_levy_foundations_levyKhintchineTriple
import Definitions.hex_01.hex_c6.Def_levy_foundations_exponent
import Definitions.hex_f8.hex_78.Def_levy_foundations_isInfinitelyDivisible
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_ef.hex_9e.Def_levy_foundations_compoundPoissonTripleGivenLevyMeasure
import Theorems.hex_9a.hex_e0.Thm_levy_foundations_compoundPoissonCharFun
import Theorems.hex_93.hex_0c.Thm_levy_foundations_compoundPoissonTripleExponentIdentity

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {τ Y : ℕ → Ω → ℝ}
    {r : ℝ≥0} {ν' : Measure ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν']
    (hd : LevyFoundations.IsCompoundPoissonDriver τ Y r ν' μ)
    (hr : 0 < r) (b : ℝ) (t : ℝ≥0)
    (hlevy : LevyFoundations.isLevyMeasure ((r : ℝ≥0∞) • ν'))
    (ξ : ℝ) :
    charFun (μ.map (LevyFoundations.compoundPoisson b τ Y (t : ℝ))) ξ =
      Complex.exp ((t : ℝ) * LevyFoundations.exponent
        (LevyFoundations.compoundPoissonTripleGivenLevyMeasure b r ν' hlevy) ξ) := by
  rw [levy_foundations_compoundPoissonTripleExponentIdentity b r ν' hlevy ξ]
  exact levy_foundations_compoundPoissonCharFun hd hr b t ξ
