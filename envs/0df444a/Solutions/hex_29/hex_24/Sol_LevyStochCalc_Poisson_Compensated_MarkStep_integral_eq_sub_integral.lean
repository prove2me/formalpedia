-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.MarkStep.integral_eq_sub_integral
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:26:19.615299+00:00
-- url     : https://prove2.me/submissions/f4a1a965-c74c-4fb8-91b0-7f1d9373ebf3

import Definitions.hex_43.hex_7e.Def_SourceProof_64e5e836994ceb2ae7c553a4

import Definitions.hex_f2.hex_f0.Def_LevyStochCalc_Poisson_MarkStepPathwise_F000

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

theorem _root_.solution (N : PoissonRandomMeasure P ν) (G : MarkStep Ω E ν g) (t : ℝ)
    (ω : Ω) (hfin : ∀ i (k : Fin G.K),
      N.N ω (Set.Ioc (min (g.p i) t) (min (g.p (i + 1)) t) ×ˢ G.B k) ≠ ⊤) :
    G.integral N t ω
      = (∫ q, (Set.Iic t).indicator (fun _ => (1 : ℝ)) q.1 * G.eval q.1 q.2 ω ∂(N.N ω))
        - ∫ q, (Set.Iic t).indicator (fun _ => (1 : ℝ)) q.1 * G.eval q.1 q.2 ω
            ∂(referenceIntensity ν) := by
  first
  | exact Prove2MeSourceProof.h_64e5e836994ceb2ae7c553a4
  | apply Prove2MeSourceProof.h_64e5e836994ceb2ae7c553a4 <;> assumption

