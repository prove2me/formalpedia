-- Prove2me | Definitions.hex_4c.hex_47.Def_SourceProof_7b931b942013dd35fd86fb89
-- name    : SourceProof_7b931b942013dd35fd86fb89
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:45:54.325696+00:00
-- url     : https://prove2.me/theorems/4c478595-35d1-5f2e-a6f3-28120317d14d
-- title:
--   Source proof: komlos Formula succ
-- statement:
--   This module preserves the source proof of komlos Formula succ in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L230-L234

import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001
import Definitions.hex_33.hex_d7.Def_SourceProof_a755254fb8ea7e90f5f58197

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

theorem _root_.Prove2MeSourceProof.h_7b931b942013dd35fd86fb89 (x : ℕ → ℕ → E) (cw : ℕ → ℕ → StdSimplex ℝ ℕ) (k i n : ℕ) :
    komlosFormula x cw (k + 1) i n =
      (cw (k + 1) n).weights.sum fun j c ↦ c • komlosFormula x cw k i j := by
  simp only [komlosFormula, Convexity.iteratedComb]
  exact _root_.Prove2MeSourceProof.h_a755254fb8ea7e90f5f58197 _ _ _
variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


