-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.exists_itoIntegralL2_brownian_progMeas
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:23:41.496263+00:00
-- url     : https://prove2.me/submissions/90576f02-07d8-4e2f-bb45-20a73e888195

import Definitions.hex_0c.hex_a0.Def_SourceProof_557f52677e345dfcfa63b53b

import Definitions.hex_88.hex_19.Def_LevyStochCalc_Brownian_ItoL2CompletionExistence_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian Itô integral: existence of the `L²` integral

Adaptedness, integrability and conditional-expectation identities for the
simple-integrand Brownian integral, and the existence statements they yield for
the `L²` Itô integral of a bounded, respectively progressively measurable and
square-integrable, integrand against a Brownian motion `W` on a Brownian
filtration `ℱ`.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

set_option maxHeartbeats 1600000 in
-- maxHeartbeats: typechecker budget for proof-heavy goal below.

theorem _root_.solution     {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsBrownianFiltration W ℱ)
    {T : ℝ} (hT : 0 < T)
    (H : Ω → ℝ → ℝ)
    (h_meas : Measurable (Function.uncurry H))
    (h_progMeas : Probability.ProgressivelyMeasurable ℱ H)
    (h_sq_int : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    ∃ Mlp : MeasureTheory.Lp ℝ 2 P,
      MeasureTheory.eLpNorm (↑↑Mlp : Ω → ℝ) 2 P ^ (2 : ℝ)
        = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
            (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
  first
  | exact Prove2MeSourceProof.h_557f52677e345dfcfa63b53b
  | apply Prove2MeSourceProof.h_557f52677e345dfcfa63b53b <;> assumption

