-- Prove2me | Definitions.hex_1b.hex_f9.Def_LevyStochCalc_Brownian_CellCharacter_F000
-- name    : LevyStochCalc_Brownian_CellCharacter_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-20T19:51:48.831188+00:00
-- url     : https://prove2.me/theorems/1bf98177-37fe-4484-b385-afc90ff9b085
-- title:
--   Source declarations: LevyStochCalc.Brownian.CellCharacter
-- statement:
--   Source-preserving extracted declarations from LevyStochCalc.Brownian.CellCharacter. Existing definitions, lemmas, instances, proofs and elaboration context are retained; generated import closure remains under review.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_76.hex_e1.Def_LevyStochCalc_Brownian_ItoTrigIncrement_F000
import Definitions.hex_dd.hex_a6.Def_LevyStochCalc_Brownian_ItoVersionExists_F000
import Definitions.hex_ce.hex_15.Def_LevyStochCalc_Brownian_ItoVersionExists_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The trigonometric functions of a Brownian increment are Itô processes

For a continuous version `X` of `∫ 1_{(a,b]} dW`, Itô's formula for the scaled cosine and sine
says that `cos (l X)` and `sin (l X)` are themselves Itô processes: their integrands are
`∓ l sin (l X) 1_{(a,b]}` and `± l cos (l X) 1_{(a,b]}` and their drifts are
`−(l²/2) cos (l X) 1_{(a,b]}²` and `−(l²/2) sin (l X) 1_{(a,b]}²`, with initial value `1` and `0`.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

section Version

variable {P : Measure Ω} [IsProbabilityMeasure P] {W : LevyStochCalc.Brownian.BrownianMotion P}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {hℱ : IsBrownianFiltration W ℱ}
  {a b : ℝ}
  {hm : Measurable (Function.uncurry (indIoc Ω a b))}
  {hp : Probability.ProgressivelyMeasurable ℱ (indIoc Ω a b)}
  {hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
    (‖indIoc Ω a b ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤}
  {X : ℝ → Ω → ℝ}

/-- The drift of a trigonometric function of a Brownian increment. -/
noncomputable def trigDriftCell (l : ℝ) (g : ℝ → ℝ) (X : ℝ → Ω → ℝ) (a b : ℝ) (ω : Ω)
    (s : ℝ) : ℝ :=
  1 / 2 * ((-l ^ 2 * g (X s ω)) * indIoc Ω a b ω s ^ 2)
end Version

end LevyStochCalc.Brownian.Ito


