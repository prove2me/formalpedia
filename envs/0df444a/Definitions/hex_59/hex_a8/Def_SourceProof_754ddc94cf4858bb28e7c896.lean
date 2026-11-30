-- Prove2me | Definitions.hex_59.hex_a8.Def_SourceProof_754ddc94cf4858bb28e7c896
-- name    : SourceProof_754ddc94cf4858bb28e7c896
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:59:15.85066+00:00
-- url     : https://prove2.me/theorems/59a88f7d-6ede-543a-aa7f-d84dd4cf912c
-- title:
--   Source proof: is Real Quasimartingale
-- statement:
--   This module preserves the source proof of is Real Quasimartingale in the Basic development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L189-L193

import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52
import Definitions.hex_07.hex_3b.Def_SourceProof_025f0ac17d2e2e5a531c8a97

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

theorem _root_.Prove2MeSourceProof.h_754ddc94cf4858bb28e7c896 [SigmaFiniteFiltration μ 𝓕]
    (hX : Submartingale X 𝓕 μ) :
    IsRealQuasimartingale 𝓕 X μ :=
  ⟨hX.stronglyAdapted.adapted, hX.integrable,
    fun t ↦ ⟨μ[X t] - μ[X ⊥], fun S ↦ (_root_.Prove2MeSourceProof.h_025f0ac17d2e2e5a531c8a97 (hX := hX)) S t⟩⟩
end ProbabilityTheory


