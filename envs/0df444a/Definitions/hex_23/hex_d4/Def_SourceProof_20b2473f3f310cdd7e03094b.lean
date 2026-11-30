-- Prove2me | Definitions.hex_23.hex_d4.Def_SourceProof_20b2473f3f310cdd7e03094b
-- name    : SourceProof_20b2473f3f310cdd7e03094b
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:16:25.298139+00:00
-- url     : https://prove2.me/theorems/23d42686-7a93-4ac3-b320-db000fb1ea61
-- title:
--   Source proof: upper Crossing Time congr
-- statement:
--   This module preserves the source proof of upper Crossing Time congr in the Upcrossing development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L34-L45

import Definitions.hex_ad.hex_60.Def_SourceProof_0879e6931d5e15138232de8d

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/

@[expose] public section

namespace MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem _root_.Prove2MeSourceProof.h_20b2473f3f310cdd7e03094b
    (hIic : ∀ i ω, f i ω ≤ a ↔ g i ω ≤ a) (hIci : ∀ i ω, b ≤ f i ω ↔ b ≤ g i ω) (n : ℕ) :
    upperCrossingTime a b f N n = upperCrossingTime a b g N n := by
  have hIic' : ∀ i ω, f i ω ∈ Set.Iic a ↔ g i ω ∈ Set.Iic a := hIic
  have hIci' : ∀ i ω, f i ω ∈ Set.Ici b ↔ g i ω ∈ Set.Ici b := hIci
  induction n with
  | zero => rfl
  | succ n ih =>
    ext ω
    rw [upperCrossingTime_succ_eq, upperCrossingTime_succ_eq, lowerCrossingTime,
      lowerCrossingTime, ih, _root_.Prove2MeSourceProof.h_0879e6931d5e15138232de8d hIic', _root_.Prove2MeSourceProof.h_0879e6931d5e15138232de8d hIci']
end MeasureTheory


