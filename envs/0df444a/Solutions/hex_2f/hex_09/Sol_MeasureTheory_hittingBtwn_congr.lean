-- Prove2me | solution 1 for MeasureTheory.hittingBtwn_congr
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:36:52.846453+00:00
-- url     : https://prove2.me/submissions/d64abe0e-d65a-46b7-b71b-7fb549c64b20

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

set_option autoImplicit false


theorem solution {s : Set ℝ}
    (h : ∀ i ω, f i ω ∈ s ↔ g i ω ∈ s) (n m : ℕ) :
    hittingBtwn f s n m = hittingBtwn g s n m := by
  funext ω
  have hset : Set.Icc n m ∩ {i | f i ω ∈ s} = Set.Icc n m ∩ {i | g i ω ∈ s} := by
    ext i
    exact and_congr_right fun _ => h i ω
  have hp : (∃ j ∈ Set.Icc n m, f j ω ∈ s) ↔ (∃ j ∈ Set.Icc n m, g j ω ∈ s) := by
    exact exists_congr fun j => and_congr_right fun _ => h j ω
  simp only [hittingBtwn, hset]
  by_cases hh : ∃ j ∈ Set.Icc n m, f j ω ∈ s
  · rw [if_pos hh, if_pos (hp.mp hh)]
  · rw [if_neg hh, if_neg (mt hp.mpr hh)]

