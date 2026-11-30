-- Prove2me | solution 1 for ProbabilityTheory.IsRealQuasimartingale.integral_indicator_le_variationBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:26:31.189402+00:00
-- url     : https://prove2.me/submissions/8138c297-f0bb-40d4-9542-6c898d8d2e4a

import Definitions.hex_28.hex_6e.Def_SourceProof_2feff8ee96645f9a0d6c2624
import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52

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

theorem solution (hX : IsRealQuasimartingale 𝓕 X μ)
    (t : ι) (S : ElementaryPredictableSet 𝓕) :
    μ[(S.indicator (1 : ℝ) ● X) t] ≤ variationBound X 𝓕 μ t := by
  first
  | exact Prove2MeSourceProof.h_2feff8ee96645f9a0d6c2624
  | apply Prove2MeSourceProof.h_2feff8ee96645f9a0d6c2624 <;> assumption
