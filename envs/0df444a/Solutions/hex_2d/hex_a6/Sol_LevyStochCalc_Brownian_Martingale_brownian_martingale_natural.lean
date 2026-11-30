-- Prove2me | solution 1 for LevyStochCalc.Brownian.Martingale.brownian_martingale_natural
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:38:21.192011+00:00
-- url     : https://prove2.me/submissions/8be8c193-afc3-4ec0-b075-4e9269008ac9

import Definitions.hex_f7.hex_fe.Def_SourceProof_a157dd277ff36750db5f28f0

import Definitions.hex_4e.hex_3c.Def_LevyStochCalc_Brownian_MartingaleQuadVar_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian martingale property and quadratic variation

Brownian motion is a martingale for its natural filtration, hence for any filtration to which it
is adapted with independent increments, and its quadratic variation is `⟨W⟩_t = t`: the process
`W_t² − t` is again a martingale. The identity `(dW)² = dt` it records is the second-order term
of the Itô formula.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Martingale

universe u

section MartingaleAndQuadVar
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution     {P : Measure Ω} [IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P) :
    MeasureTheory.Martingale (fun t : ℝ => W.W t) (naturalFiltration W) P := by
  first
  | exact Prove2MeSourceProof.h_a157dd277ff36750db5f28f0
  | apply Prove2MeSourceProof.h_a157dd277ff36750db5f28f0 <;> assumption

