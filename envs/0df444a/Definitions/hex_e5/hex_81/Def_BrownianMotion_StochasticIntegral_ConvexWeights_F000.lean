-- Prove2me | Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
-- name    : BrownianMotion_StochasticIntegral_ConvexWeights_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:56:21.776351+00:00
-- url     : https://prove2.me/theorems/e581119c-502c-4c97-8551-bc37fbac1f33
-- title:
--   BrownianMotion supporting definitions in ConvexWeights
-- statement:
--   BrownianMotion supporting definitions in ConvexWeights. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L18-L23

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-
# Lemmas on StdSimplex
-/

@[expose] public section

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

namespace Convexity

open StdSimplex

/-- Given a doubly-indexed family of convex weights `cw : ℕ → ℕ → StdSimplex R ℕ`,
`iteratedComb cw k n` is the iterated convex multiplication obtained by combining
the weights `cw 0 n, cw 1 n, …, cw k n` via `iConvexComb`. -/
public noncomputable def iteratedComb (cw : ℕ → ℕ → StdSimplex R ℕ) : ℕ → ℕ → StdSimplex R ℕ
  | 0 => cw 0
  | k + 1 => fun n ↦ iConvexComb (cw (k + 1) n) (iteratedComb cw k)
open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

end Convexity


