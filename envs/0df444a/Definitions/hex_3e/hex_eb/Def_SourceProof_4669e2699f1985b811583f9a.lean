-- Prove2me | Definitions.hex_3e.hex_eb.Def_SourceProof_4669e2699f1985b811583f9a
-- name    : SourceProof_4669e2699f1985b811583f9a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:39:29.229177+00:00
-- url     : https://prove2.me/theorems/3eeb5290-8d04-479f-a6c0-10a3b28eea85
-- title:
--   Source proof: komlos Formula mem convex Tail
-- statement:
--   This module preserves the source proof of komlos Formula mem convex Tail in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L236-L245

import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001
import Definitions.hex_ea.hex_65.Def_SourceProof_213831d0d4b35a9c2c7c75ff
import Definitions.hex_4c.hex_47.Def_SourceProof_7b931b942013dd35fd86fb89
import Definitions.hex_ab.hex_ab.Def_SourceProof_dcc31fb390bdc7c167cbf47b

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


theorem _root_.Prove2MeSourceProof.h_4669e2699f1985b811583f9a (x : ℕ → ℕ → E) {cw : ℕ → ℕ → StdSimplex ℝ ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) {i k : ℕ} (hik : i ≤ k) :
    komlosFormula x cw k i ∈ convexTail (komlosFormula x cw i i) := by
  induction k, hik using Nat.le_induction with
  | base => exact _root_.Prove2MeSourceProof.h_213831d0d4b35a9c2c7c75ff _
  | succ k _ ih =>
    rw [show komlosFormula x cw (k + 1) i = _ from funext (_root_.Prove2MeSourceProof.h_7b931b942013dd35fd86fb89 x cw k i)]
    exact _root_.Prove2MeSourceProof.h_dcc31fb390bdc7c167cbf47b ih (hcw (k + 1))
variable [CompleteSpace E]

open StdSimplex

-- todo: check measurability hypothesis/conclusion


