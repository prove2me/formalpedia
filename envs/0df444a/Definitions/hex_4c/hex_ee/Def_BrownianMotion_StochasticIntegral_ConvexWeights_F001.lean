-- Prove2me | Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
-- name    : BrownianMotion_StochasticIntegral_ConvexWeights_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:56:09.407175+00:00
-- url     : https://prove2.me/theorems/4cee9c20-8c42-4ed8-8b47-7bc30dbfda44
-- title:
--   BrownianMotion supporting definitions in ConvexWeights
-- statement:
--   BrownianMotion supporting definitions in ConvexWeights. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L65-L72

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-
# Lemmas on StdSimplex
-/

@[expose] public section

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

namespace Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

/-- Lean 4.36 Mathlib Lp seminorm semantics, using the pinned target's
seminorm on almost everywhere strongly measurable functions. -/
noncomputable def sourceELpNorm {α ε : Type*} [MeasurableSpace α]
    [ENorm ε] [TopologicalSpace ε] (f : α → ε) (p : ℝ≥0∞)
    (μ : Measure α) : ℝ≥0∞ :=
  by
    classical
    exact if AEStronglyMeasurable f μ then MeasureTheory.eLpNorm f p μ else ∞
end Convexity


