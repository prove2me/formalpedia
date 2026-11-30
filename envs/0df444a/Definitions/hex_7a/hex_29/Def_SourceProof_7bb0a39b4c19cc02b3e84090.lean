-- Prove2me | Definitions.hex_7a.hex_29.Def_SourceProof_7bb0a39b4c19cc02b3e84090
-- name    : SourceProof_7bb0a39b4c19cc02b3e84090
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:32:35.213493+00:00
-- url     : https://prove2.me/theorems/7a29bcab-0437-492d-9099-62f52d88e9e9
-- title:
--   Source proof: upcrossings Before congr
-- statement:
--   This module preserves the source proof of upcrossings Before congr in the Upcrossing development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L61-L64

import Definitions.hex_23.hex_d4.Def_SourceProof_20b2473f3f310cdd7e03094b
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/

@[expose] public section

namespace MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem _root_.Prove2MeSourceProof.h_7bb0a39b4c19cc02b3e84090
    (hIic : ∀ i ω, f i ω ≤ a ↔ g i ω ≤ a) (hIci : ∀ i ω, b ≤ f i ω ↔ b ≤ g i ω) :
    upcrossingsBefore a b f N ω = upcrossingsBefore a b g N ω := by
  simp_rw [upcrossingsBefore, _root_.Prove2MeSourceProof.h_20b2473f3f310cdd7e03094b hIic hIci]
end MeasureTheory


