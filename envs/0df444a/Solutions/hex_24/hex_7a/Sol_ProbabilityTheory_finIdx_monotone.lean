-- Prove2me | solution 1 for ProbabilityTheory.finIdx_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:22:47.766167+00:00
-- url     : https://prove2.me/submissions/e2512eb4-5c51-4987-bed3-5ba61b5c01c1

import Definitions.hex_37.hex_50.Def_SourceProof_a5192821cf55d6ffddf3ace8
import Definitions.hex_da.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}



variable {F : Finset ι} {t : ι} {k l : ℕ}

theorem solution (hF : ∀ s ∈ F, s ≤ t) : Monotone (finIdx F t) := by
  first
  | exact Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8
  | apply Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 <;> assumption
