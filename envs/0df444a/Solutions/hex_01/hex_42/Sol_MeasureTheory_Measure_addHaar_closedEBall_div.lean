-- Prove2me | solution 1 for MeasureTheory.Measure.addHaar_closedEBall_div
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:05:26.989655+00:00
-- url     : https://prove2.me/submissions/35799e86-cc39-4f9f-9929-c88c8e52b741

import Definitions.hex_75.hex_07.Def_SourceProof_42193fa7982cadebd8e63a52
import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Topology.MetricSpace.MetricSeparated


/-!
# Measure theory lemmas to be upstreamed to Mathlib
-/


open MeasureTheory WithLp

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

section CondExp

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

end CondExp

attribute [fun_prop] aemeasurable_id'

namespace ProbabilityTheory

section covariance

end covariance

end ProbabilityTheory

--generalizing `MeasureTheory.Measure.addHaar_ball_center`

open Metric


theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x y : E) (r s : ℝ≥0∞) :
    μ (closedEBall x r) / μ (closedEBall y s) = (r / s) ^ Module.finrank ℝ E := by
  first
  | exact Prove2MeSourceProof.h_42193fa7982cadebd8e63a52
  | apply Prove2MeSourceProof.h_42193fa7982cadebd8e63a52 <;> assumption
