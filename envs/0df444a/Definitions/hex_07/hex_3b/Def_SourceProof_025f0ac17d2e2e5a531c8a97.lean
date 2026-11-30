-- Prove2me | Definitions.hex_07.hex_3b.Def_SourceProof_025f0ac17d2e2e5a531c8a97
-- name    : SourceProof_025f0ac17d2e2e5a531c8a97
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:38.693699+00:00
-- url     : https://prove2.me/theorems/073b8144-6c2c-47d2-8dd6-ef58ab8e7dad
-- title:
--   Source proof: integral elementary Predictable Set indicator le
-- statement:
--   This module preserves the source proof of integral elementary Predictable Set indicator le in the Basic development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L178-L187

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Definitions.hex_dc.hex_da.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F008
import Definitions.hex_a6.hex_22.Def_SourceProof_0f820bc682a87718b9b41fef
import Definitions.hex_f8.hex_e4.Def_SourceProof_4bd1de14e85dbdedd6befa21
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


theorem _root_.Prove2MeSourceProof.h_025f0ac17d2e2e5a531c8a97
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) (S : ElementaryPredictableSet 𝓕)
    (t : ι) :
    μ[(S.indicator (1 : ℝ) ● X) t] ≤ μ[X t] - μ[X ⊥] := by
  rw [_root_.Prove2MeSourceProof.h_4bd1de14e85dbdedd6befa21 hX.integrable]
  simp_rw [integral_sub (hX.integrable _).integrableOn (hX.integrable _).integrableOn]
  exact (_root_.Prove2MeSourceProof.h_0f820bc682a87718b9b41fef (hX := hX)) S.set S.I t S.le_of_mem_I S.measurableSet_set
    S.pairwiseDisjoint
end ProbabilityTheory


