-- Prove2me | Definitions.hex_a5.hex_81.Def_SourceProof_53c0ad052b7a7bd62948a507
-- name    : SourceProof_53c0ad052b7a7bd62948a507
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:48:43.848311+00:00
-- url     : https://prove2.me/theorems/a5815259-f04a-41fd-8d1a-38751eafcccc
-- title:
--   Source proof: komlos Formula congr
-- statement:
--   This module preserves the source proof of komlos Formula congr in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L224-L228

import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001
import Definitions.hex_ac.hex_71.Def_SourceProof_ba3945b4db62481c4d2382ff

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/

@[expose] public section

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem _root_.Prove2MeSourceProof.h_53c0ad052b7a7bd62948a507 (x : ℕ → ℕ → E) {cw1 : ℕ → ℕ → StdSimplex ℝ ℕ}
  {cw2 : ℕ → ℕ → StdSimplex ℝ ℕ} {k : ℕ} (h : ∀ k' ≤ k, cw1 k' = cw2 k') :
  komlosFormula x cw1 k = komlosFormula x cw2 k := by
  unfold komlosFormula; rw [_root_.Prove2MeSourceProof.h_ba3945b4db62481c4d2382ff]
  exact h
variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


