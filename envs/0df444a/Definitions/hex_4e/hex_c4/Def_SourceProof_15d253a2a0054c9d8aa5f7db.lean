-- Prove2me | Definitions.hex_4e.hex_c4.Def_SourceProof_15d253a2a0054c9d8aa5f7db
-- name    : SourceProof_15d253a2a0054c9d8aa5f7db
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:22:15.746618+00:00
-- url     : https://prove2.me/theorems/4ec47ec1-012b-43d7-87b8-7535487ee552
-- title:
--   Source proof: add Haar closed EBall
-- statement:
--   This module preserves the source proof of add Haar closed EBall in the Measure Theory development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L228-L243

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

@[expose] public section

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

namespace MeasureTheory
namespace Measure

theorem _root_.Prove2MeSourceProof.h_15d253a2a0054c9d8aa5f7db {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (r : ℝ≥0∞) :
    μ (closedEBall x r) = r ^ Module.finrank ℝ E * μ (ball (0 : E) 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Module.finrank_zero_of_subsingleton, pow_zero, one_mul,
      Subsingleton.eq_univ_of_nonempty ⟨x, mem_closedEBall_self⟩,
      Subsingleton.eq_univ_of_nonempty (nonempty_ball.2 one_pos)]
  rcases eq_top_or_lt_top r with rfl | hr
  · rw [closedEBall_top, MeasureTheory.measure_univ_of_isAddLeftInvariant,
      ENNReal.top_pow Module.finrank_pos.ne', ENNReal.top_mul (measure_ball_pos μ _ one_pos).ne']
  lift r to ℝ≥0 using hr.ne
  rw [closedEBall_coe, MeasureTheory.Measure.addHaar_closedBall μ x r.coe_nonneg,
    ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
end Measure
end MeasureTheory

section covariance

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → ℝ} (c : ℝ)

end ProbabilityTheory

open ProbabilityTheory MeasurableSpace

end covariance


