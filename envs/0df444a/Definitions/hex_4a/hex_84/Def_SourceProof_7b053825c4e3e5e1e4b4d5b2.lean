-- Prove2me | Definitions.hex_4a.hex_84.Def_SourceProof_7b053825c4e3e5e1e4b4d5b2
-- name    : SourceProof_7b053825c4e3e5e1e4b4d5b2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:16:25.32629+00:00
-- url     : https://prove2.me/theorems/4a84abe9-6d8d-4774-bafb-ec9f8d67878d
-- title:
--   Source proof: source ELp Norm of aestrongly Measurable
-- statement:
--   This module preserves the source proof of source ELp Norm of aestrongly Measurable in the Convex Weights development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean

import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001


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

theorem _root_.Prove2MeSourceProof.h_7b053825c4e3e5e1e4b4d5b2 {α ε : Type*} [MeasurableSpace α]
    [ENorm ε] [TopologicalSpace ε] {f : α → ε} {p : ℝ≥0∞} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    sourceELpNorm f p μ = MeasureTheory.eLpNorm f p μ := by
  simp [Convexity.sourceELpNorm, hf]
end Convexity


