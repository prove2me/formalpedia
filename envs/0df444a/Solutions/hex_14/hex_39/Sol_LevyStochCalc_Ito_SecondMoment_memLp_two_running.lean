-- Prove2me | solution 1 for LevyStochCalc.Ito.SecondMoment.memLp_two_running
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:12:04.919654+00:00
-- url     : https://prove2.me/submissions/1f586631-dd37-4c51-95f9-f9c794b5f928

import Definitions.hex_f0.hex_4f.Def_SourceProof_20d586a8e09491862e290520

import Definitions.hex_05.hex_c8.Def_LevyStochCalc_Ito_SecondMomentToolkit_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Auxiliary lemmas for the second moment of an Itô–Lévy process

The `L²` lemmas behind the expectation form of the quadratic Itô formula: the second moment of a
square-integrable variable as the real part of its energy, the expansion of the square of a sum,
the evaluation of a square-integrable martingale paired against a variable measurable at an
earlier time, and the exchange of a time integral with a pairing. The running integral
`∫_0^s b_r dr` of a drift over a window `[0, T]` is introduced as a jointly measurable function of
the sample point and the time, together with the pathwise identities
`(∫_0^T b)² = 2 ∫_0^T (∫_0^s b) b_s ds` and, for two integrable functions,
`(∫_0^T b)(∫_0^T b') = ∫_0^T ((∫_0^s b) b'_s + b_s (∫_0^s b')) ds`; and the polarised isometry for
the Brownian integral, the expected product of two Brownian integrals at a time being the expected
time integral of the product of their integrands.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Ito.SecondMoment

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Toolkit

end Toolkit

section Running

variable (b : ℝ → Ω → ℝ) (T : ℝ)

variable {b T}

theorem _root_.solution (hbm : Measurable (Function.uncurry fun ω s => b s ω))
    (hbq : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖b s ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    MemLp (running b T) 2 (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  first
  | exact Prove2MeSourceProof.h_20d586a8e09491862e290520
  | apply Prove2MeSourceProof.h_20d586a8e09491862e290520 <;> assumption

