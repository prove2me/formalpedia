-- Prove2me | Definitions.hex_5c.hex_01.Def_SourceProof_6b8cc341b10b8c37e93bd238
-- name    : SourceProof_6b8cc341b10b8c37e93bd238
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:32:00.609695+00:00
-- url     : https://prove2.me/theorems/5c01dba4-1d28-56e5-b7a0-5484cd65ce0f
-- title:
--   Source proof: coe to Lp symm eq
-- statement:
--   This module preserves the source proof of coe to Lp symm eq in the Measure Theory development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L73-L74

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

namespace MeasurableEquiv
theorem _root_.Prove2MeSourceProof.h_6b8cc341b10b8c37e93bd238 {ι : Type*} :
    ⇑(MeasurableEquiv.toLp 2 (ι → ℝ)).symm = ⇑(EuclideanSpace.equiv ι ℝ) := rfl
end MeasurableEquiv

--generalizing `MeasureTheory.Measure.addHaar_ball_center`

open Metric

section covariance

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → ℝ} (c : ℝ)

end ProbabilityTheory

open ProbabilityTheory MeasurableSpace

end covariance


