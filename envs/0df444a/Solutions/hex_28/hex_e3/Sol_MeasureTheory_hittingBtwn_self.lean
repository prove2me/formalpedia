-- Prove2me | solution 1 for MeasureTheory.hittingBtwn_self
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:40:39.622095+00:00
-- url     : https://prove2.me/submissions/93fda762-f319-4824-8de6-538a5912c31b

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

@[simp]
theorem solution [ConditionallyCompletePartialOrderInf ι]
    (f : ι → Ω → β) (s : Set β) (n : ι) (ω : Ω) :
    hittingBtwn f s n n ω = n := by
  unfold hittingBtwn
  by_cases h : ∃ j ∈ Set.Icc n n, f j ω ∈ s
  · rw [if_pos h, Set.Icc_self]
    have hn : f n ω ∈ s := by
      obtain ⟨j, hj, hjs⟩ := h
      rw [Set.mem_Icc] at hj
      rw [le_antisymm hj.2 hj.1] at hjs
      exact hjs
    rw [Set.singleton_inter_of_mem (a := n) (by simpa using hn), csInf_singleton]
  · rw [if_neg h]
