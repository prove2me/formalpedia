-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.MarkStep.markedPredictable_evalTo
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:26:15.715133+00:00
-- url     : https://prove2.me/submissions/97be0ee3-6a66-4641-9cf1-b77cdc9b51ba

import Definitions.hex_27.hex_e6.Def_SourceProof_4e84e0944366bca12237e964

import Definitions.hex_36.hex_d3.Def_LevyStochCalc_Poisson_Compensator_F000
import Definitions.hex_09.hex_6d.Def_LevyStochCalc_Poisson_Compensator_F001
import Definitions.hex_9b.hex_a1.Def_LevyStochCalc_Poisson_MarkStepIncrement_F003

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The mark-step approximants are pathwise and predictable

The approximants the compensated integral is built from are finite combinations of indicators of
time–mark rectangles with coefficients known at the left endpoint of their piece. Their integral
against any measure finite on those rectangles is the matching finite combination, so over the
whole horizon the approximant's compensated integral is the difference of its integrals against
the random measure and against the reference intensity. Adaptedness of the coefficients makes the
approximant predictable, which is what the compensator identity asks for.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {ν : Measure E} [SigmaFinite ν] {P : Measure Ω} [IsProbabilityMeasure P] {g : TimeGrid}

namespace MarkStep

theorem _root_.solution (G : MarkStep Ω E ν g)
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (hG : G.Adapted ℱ) (t : ℝ) :
    Probability.MarkedPredictable ℱ ν
      fun ω s e => (Set.Iic t).indicator (fun _ => (1 : ℝ)) s * G.eval s e ω := by
  first
  | exact Prove2MeSourceProof.h_4e84e0944366bca12237e964
  | apply Prove2MeSourceProof.h_4e84e0944366bca12237e964 <;> assumption

