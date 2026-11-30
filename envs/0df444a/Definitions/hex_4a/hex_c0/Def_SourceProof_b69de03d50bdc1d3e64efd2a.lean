-- Prove2me | Definitions.hex_4a.hex_c0.Def_SourceProof_b69de03d50bdc1d3e64efd2a
-- name    : SourceProof_b69de03d50bdc1d3e64efd2a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:07.092437+00:00
-- url     : https://prove2.me/theorems/4ac0a45d-df0a-4da0-b029-5f21abc3b103
-- title:
--   Source proof: lower Crossing Time congr
-- statement:
--   This module preserves the source proof of lower Crossing Time congr in the Upcrossing development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L47-L53

import Definitions.hex_ad.hex_60.Def_SourceProof_0879e6931d5e15138232de8d
import Definitions.hex_23.hex_d4.Def_SourceProof_20b2473f3f310cdd7e03094b

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/

@[expose] public section

namespace MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem _root_.Prove2MeSourceProof.h_b69de03d50bdc1d3e64efd2a
    (hIic : ∀ i ω, f i ω ≤ a ↔ g i ω ≤ a) (hIci : ∀ i ω, b ≤ f i ω ↔ b ≤ g i ω) (n : ℕ) :
    lowerCrossingTime a b f N n = lowerCrossingTime a b g N n := by
  ext ω
  rw [lowerCrossingTime, lowerCrossingTime, _root_.Prove2MeSourceProof.h_20b2473f3f310cdd7e03094b hIic hIci,
    _root_.Prove2MeSourceProof.h_0879e6931d5e15138232de8d hIic]
end MeasureTheory


