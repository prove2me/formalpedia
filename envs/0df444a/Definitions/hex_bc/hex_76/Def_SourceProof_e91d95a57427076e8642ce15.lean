-- Prove2me | Definitions.hex_bc.hex_76.Def_SourceProof_e91d95a57427076e8642ce15
-- name    : SourceProof_e91d95a57427076e8642ce15
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:17:01.201665+00:00
-- url     : https://prove2.me/theorems/bc76762b-d4c5-452c-bcc5-42f304e668e8
-- title:
--   Source proof: add Haar closed EBall center
-- statement:
--   This module preserves the source proof of add Haar closed EBall center in the Measure Theory development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L218-L226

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

theorem _root_.Prove2MeSourceProof.h_e91d95a57427076e8642ce15 {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] (x : E)
    (r : ℝ≥0∞) :
    μ (closedEBall x r) = μ (closedEBall (0 : E) r) := by
  have : closedEBall (0 : E) r = (x + ·) ⁻¹' closedEBall x r := by
    ext y
    simp [edist_eq_enorm_sub]
  rw [this, measure_preimage_add]
end Measure
end MeasureTheory

section covariance

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → ℝ} (c : ℝ)

end ProbabilityTheory

open ProbabilityTheory MeasurableSpace

end covariance


