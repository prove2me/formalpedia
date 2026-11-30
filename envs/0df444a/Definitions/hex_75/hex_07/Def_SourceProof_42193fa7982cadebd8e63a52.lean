-- Prove2me | Definitions.hex_75.hex_07.Def_SourceProof_42193fa7982cadebd8e63a52
-- name    : SourceProof_42193fa7982cadebd8e63a52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:20:39.748902+00:00
-- url     : https://prove2.me/theorems/750762e7-819c-44b1-8305-3a94c3875ba3
-- title:
--   Source proof: add Haar closed EBall div
-- statement:
--   This module preserves the source proof of add Haar closed EBall div in the Measure Theory development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L245-L253

import Definitions.hex_4e.hex_c4.Def_SourceProof_15d253a2a0054c9d8aa5f7db
import Definitions.hex_6a.hex_14.Def_SourceProof_82d03b7d8e7ead6a272964d8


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

                                     

namespace ProbabilityTheory

section covariance

end covariance

end ProbabilityTheory

--generalizing `MeasureTheory.Measure.addHaar_ball_center`

open Metric

namespace MeasureTheory
namespace Measure

theorem _root_.Prove2MeSourceProof.h_42193fa7982cadebd8e63a52 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x y : E) (r s : ℝ≥0∞) :
    μ (closedEBall x r) / μ (closedEBall y s) = (r / s) ^ Module.finrank ℝ E := by
  rw [_root_.Prove2MeSourceProof.h_15d253a2a0054c9d8aa5f7db, _root_.Prove2MeSourceProof.h_15d253a2a0054c9d8aa5f7db,
    ENNReal.mul_div_mul_right _ _ (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne,
    _root_.Prove2MeSourceProof.h_82d03b7d8e7ead6a272964d8]
end Measure
end MeasureTheory

section covariance

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → ℝ} (c : ℝ)

end ProbabilityTheory

open ProbabilityTheory MeasurableSpace

end covariance


