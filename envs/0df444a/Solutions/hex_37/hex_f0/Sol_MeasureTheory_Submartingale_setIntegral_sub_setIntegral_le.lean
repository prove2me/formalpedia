-- Prove2me | solution 1 for MeasureTheory.Submartingale.setIntegral_sub_setIntegral_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:19:09.821305+00:00
-- url     : https://prove2.me/submissions/f253d18b-f7be-485d-a076-39d79b6143d4

import Definitions.hex_df.hex_ee.Def_SourceProof_f0bb171146dcb9822fdb5280
import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Notation

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/


open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/

omit [OrderBot ι] in

theorem solution
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) {s t : ι} (hst : s ≤ t) {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) :
    ∫ ω in B, X t ω ∂μ - ∫ ω in B, X s ω ∂μ ≤ μ[X t] - μ[X s] := by
  exact Prove2MeSourceProof.h_f0bb171146dcb9822fdb5280 (𝓕 := 𝓕) hX hst hB
