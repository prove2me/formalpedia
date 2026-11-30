-- Prove2me | solution 1 for komlos_base
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:05:43.628051+00:00
-- url     : https://prove2.me/submissions/2f12eaa3-1f48-4890-a56c-ad0007c55807

import Definitions.hex_c5.hex_ed.Def_SourceProof_fdebe5d5d49f6961eb7350d0
import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

theorem solution {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) :
    ∃ (cw : ℕ → ℕ → StdSimplex ℝ ℕ), (∃ glim : E,
    Tendsto (komlosFormula x cw 0 0) atTop (𝓝 glim)) ∧ ∀ n, ∀ m < n, (cw 0 n).weights m = 0 := by
  first
  | exact Prove2MeSourceProof.h_fdebe5d5d49f6961eb7350d0
  | apply Prove2MeSourceProof.h_fdebe5d5d49f6961eb7350d0 <;> assumption
