-- Prove2me | Definitions.hex_28.hex_6e.Def_SourceProof_2feff8ee96645f9a0d6c2624
-- name    : SourceProof_2feff8ee96645f9a0d6c2624
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:00:57.844415+00:00
-- url     : https://prove2.me/theorems/286e6c30-5503-5d77-8b97-c197a40af192
-- title:
--   Source proof: integral indicator le variation Bound
-- statement:
--   This module preserves the source proof of integral indicator le variation Bound in the Basic development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L41-L47

import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52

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

namespace IsRealQuasimartingale
theorem _root_.Prove2MeSourceProof.h_2feff8ee96645f9a0d6c2624 (hX : IsRealQuasimartingale 𝓕 X μ)
    (t : ι) (S : ElementaryPredictableSet 𝓕) :
    μ[(S.indicator (1 : ℝ) ● X) t] ≤ variationBound X 𝓕 μ t := by
  unfold ProbabilityTheory.variationBound
  refine le_ciSup (f := fun S ↦ ∫ x, (S.indicator 1 ● X) t x ∂μ) ?_ S
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  exact ⟨C, by simp [mem_upperBounds, hC]⟩
end IsRealQuasimartingale

/-! ### Martingales and submartingales are quasimartingales -/

end ProbabilityTheory


