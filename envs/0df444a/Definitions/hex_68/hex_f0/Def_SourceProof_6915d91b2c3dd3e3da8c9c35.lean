-- Prove2me | Definitions.hex_68.hex_f0.Def_SourceProof_6915d91b2c3dd3e3da8c9c35
-- name    : SourceProof_6915d91b2c3dd3e3da8c9c35
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:28:38.713901+00:00
-- url     : https://prove2.me/theorems/68f0a3fa-724b-5afb-bcce-6f6e7aea3def
-- title:
--   Source proof: upcrossing Strat congr
-- statement:
--   This module preserves the source proof of upcrossing Strat congr in the Upcrossing development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L55-L59

import Definitions.hex_23.hex_d4.Def_SourceProof_20b2473f3f310cdd7e03094b
import Definitions.hex_4a.hex_c0.Def_SourceProof_b69de03d50bdc1d3e64efd2a

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/

@[expose] public section

namespace MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem _root_.Prove2MeSourceProof.h_6915d91b2c3dd3e3da8c9c35
    (hIic : ∀ i ω, f i ω ≤ a ↔ g i ω ≤ a) (hIci : ∀ i ω, b ≤ f i ω ↔ b ≤ g i ω) (n : ℕ) :
    upcrossingStrat a b f N n = upcrossingStrat a b g N n := by
  ext ω
  simp_rw [upcrossingStrat, _root_.Prove2MeSourceProof.h_20b2473f3f310cdd7e03094b hIic hIci, _root_.Prove2MeSourceProof.h_b69de03d50bdc1d3e64efd2a hIic hIci]
end MeasureTheory


