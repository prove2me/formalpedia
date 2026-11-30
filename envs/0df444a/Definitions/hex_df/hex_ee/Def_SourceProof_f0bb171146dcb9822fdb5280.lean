-- Prove2me | Definitions.hex_df.hex_ee.Def_SourceProof_f0bb171146dcb9822fdb5280
-- name    : SourceProof_f0bb171146dcb9822fdb5280
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:21:11.723377+00:00
-- url     : https://prove2.me/theorems/dfeeb962-8531-4589-8390-3e9ab5e40521
-- title:
--   Source proof: set Integral sub set Integral le
-- statement:
--   This module preserves the source proof of set Integral sub set Integral le in the Basic development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L78-L88

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Notation

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/

@[expose] public section

open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/

omit [OrderBot ι] in

theorem _root_.Prove2MeSourceProof.h_f0bb171146dcb9822fdb5280
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) {s t : ι} (hst : s ≤ t) {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) :
    ∫ ω in B, X t ω ∂μ - ∫ ω in B, X s ω ∂μ ≤ μ[X t] - μ[X s] := by
  have h1 := integral_add_compl (𝓕.le _ _ hB) (hX.integrable t)
  have h2 := integral_add_compl (𝓕.le _ _ hB) (hX.integrable s)
  have h3 := hX.setIntegral_le hst hB.compl
  linarith
end ProbabilityTheory


