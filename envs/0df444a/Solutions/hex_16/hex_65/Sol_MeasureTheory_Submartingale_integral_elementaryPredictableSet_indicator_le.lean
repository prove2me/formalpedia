-- Prove2me | solution 1 for MeasureTheory.Submartingale.integral_elementaryPredictableSet_indicator_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:05:51.329052+00:00
-- url     : https://prove2.me/submissions/b31123bc-ca62-40d7-8f06-26033f6ba7de

import Definitions.hex_07.hex_3b.Def_SourceProof_025f0ac17d2e2e5a531c8a97
import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Definitions.hex_dc.hex_da.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F008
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


theorem solution
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) (S : ElementaryPredictableSet 𝓕)
    (t : ι) :
    μ[(S.indicator (1 : ℝ) ● X) t] ≤ μ[X t] - μ[X ⊥] := by
  first
  | exact Prove2MeSourceProof.h_025f0ac17d2e2e5a531c8a97
  | apply Prove2MeSourceProof.h_025f0ac17d2e2e5a531c8a97 <;> assumption
