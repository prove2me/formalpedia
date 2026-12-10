-- Prove2me | solution 1 for Ilic2026.lemma21_equality
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:20:16.381939+00:00
-- url     : https://prove2.me/submissions/af862850-3456-4ad8-828a-2003e43823de

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib
open Ilic2026

open SimpleGraph

theorem solution (x y l : ℝ) (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    (2 / (x + y) = 1 / max x y ↔ x = y) ∧ (1 / max x y = 1 / x + 1 / y - 1 / l ↔ min x y = l) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]
    constructor
    · rw [div_eq_div_iff (by linarith) (by linarith)]
      constructor
      · intro e; linarith
      · intro e; rw [e]; ring
    · constructor
      · intro e
        have e2 : 1 / x = 1 / l := by linarith
        rw [one_div, one_div, inv_inj] at e2
        exact e2
      · intro e; rw [e]; ring
  · rw [max_eq_left h, min_eq_right h]
    constructor
    · rw [div_eq_div_iff (by linarith) (by linarith)]
      constructor
      · intro e; linarith
      · intro e; rw [e]; ring
    · constructor
      · intro e
        have e2 : 1 / y = 1 / l := by linarith
        rw [one_div, one_div, inv_inj] at e2
        exact e2
      · intro e; rw [e]; ring


