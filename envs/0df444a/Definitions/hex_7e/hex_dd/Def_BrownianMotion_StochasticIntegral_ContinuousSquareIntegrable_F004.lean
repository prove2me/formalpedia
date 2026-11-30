-- Prove2me | Definitions.hex_7e.hex_dd.Def_BrownianMotion_StochasticIntegral_ContinuousSquareIntegrable_F004
-- name    : BrownianMotion_StochasticIntegral_ContinuousSquareIntegrable_F004
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:32:28.597805+00:00
-- url     : https://prove2.me/theorems/7eddbe70-0d91-42dc-8658-c2a52cab4d51
-- title:
--   BrownianMotion definitions: Continuous Square Integrable
-- statement:
--   This module preserves the definitions and supporting declarations in the Continuous Square Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ContinuousSquareIntegrable.lean#L373-L373

import Definitions.hex_18.hex_8b.Def_BrownianMotion_StochasticIntegral_Predictable_F002
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Notation
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.MetricSeparated
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Continuous square integrable martingales

-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Function TopologicalSpace
open scoped Topology ENNReal RealInnerProductSpace

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [LinearOrder ι] [TopologicalSpace ι] {X Y Z : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {τ : Ω → WithTop ι} [CompleteSpace E] [IsFiniteMeasure P]

/-! ### Continuous square integrable martingales -/

section NormedSpace

variable [NormedSpace ℝ E]

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E] [OrderBot ι] [OrderTopology ι] [SecondCountableTopology ι]
  [𝓕.IsRightContinuous]

section IsComplete

variable [𝓕.IsComplete P]

end IsComplete

variable [𝓕.IsComplete P]

attribute [to_fun] stoppedProcess_sub
end InnerProductSpace

end ProbabilityTheory


