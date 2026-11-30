-- Prove2me | solution 1 for MeasureTheory.upcrossingsBefore_lt_of_exists_upcrossing_u0027__p2m_93b72155554b
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:20:54.917973+00:00
-- url     : https://prove2.me/submissions/5892d07b-0c9b-4c94-ab62-3c776e10c804

import Definitions.hex_59.hex_ff.Def_SourceProof_93b72155554b9e3d1c9c9395
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem solution (hab : a < b) {N₁ N₂ : ℕ} (hN₁ : N ≤ N₁)
    (hN₁' : f N₁ ω ≤ a) (hN₂ : N₁ ≤ N₂) (hN₂' : b ≤ f N₂ ω) :
    upcrossingsBefore a b f N ω < upcrossingsBefore a b f (N₂ + 1) ω := by
  first
  | exact Prove2MeSourceProof.h_93b72155554b9e3d1c9c9395
  | apply Prove2MeSourceProof.h_93b72155554b9e3d1c9c9395 <;> assumption
