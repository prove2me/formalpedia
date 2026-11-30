-- Prove2me | solution 1 for Auto.aux_succAbove_last
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:34:28.231272+00:00
-- url     : https://prove2.me/submissions/d0cc7962-efb1-4e62-a4eb-a4cefbfbe47e

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (d : ℕ) (i : Fin (d + 2))
    (hi : i ≠ Fin.last (d + 1)) :
    i.succAbove (Fin.last d) = Fin.last (d + 1) := by
  have hilt : i.1 < d + 1 := by
    by_contra h
    apply hi
    apply Fin.ext
    simp [Fin.val_last]
    have hge : d + 1 ≤ i.1 := Nat.le_of_not_gt h
    have hle : i.1 ≤ d + 1 := Nat.le_of_lt_succ i.2
    linarith
  have hnot : ¬ (Fin.last d).castSucc < i := by
    intro h
    have hlt : d < i.1 := by
      change d < i.1 at h
      exact h
    linarith
  rw [Fin.succAbove_of_le_castSucc]
  · rfl
  · exact le_of_not_gt hnot
