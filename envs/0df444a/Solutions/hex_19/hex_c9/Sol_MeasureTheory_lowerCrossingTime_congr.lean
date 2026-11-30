-- Prove2me | solution 1 for MeasureTheory.lowerCrossingTime_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:15:47.423813+00:00
-- url     : https://prove2.me/submissions/6e663310-147e-4dd4-8a6e-6b9afb4af5c2

import Definitions.hex_4a.hex_c0.Def_SourceProof_b69de03d50bdc1d3e64efd2a
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem solution
    (hIic : ∀ i ω, f i ω ≤ a ↔ g i ω ≤ a) (hIci : ∀ i ω, b ≤ f i ω ↔ b ≤ g i ω) (n : ℕ) :
    lowerCrossingTime a b f N n = lowerCrossingTime a b g N n := by
  first
  | exact Prove2MeSourceProof.h_b69de03d50bdc1d3e64efd2a
  | apply Prove2MeSourceProof.h_b69de03d50bdc1d3e64efd2a <;> assumption
