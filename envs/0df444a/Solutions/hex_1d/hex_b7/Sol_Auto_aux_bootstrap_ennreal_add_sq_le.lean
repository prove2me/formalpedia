-- Prove2me | solution 1 for Auto.aux_bootstrap_ennreal_add_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T11:43:55.767221+00:00
-- url     : https://prove2.me/submissions/055ed62f-f540-4a42-a135-06235fdb5623

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.ENNReal.Real

open Set
open scoped ENNReal

set_option autoImplicit false

theorem solution (u v : ℝ≥0∞) :
    (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
  rcases le_total u v with h | h
  all_goals
    obtain ⟨w, rfl⟩ := exists_add_of_le h
    rw [le_iff_exists_add]
    exact ⟨w ^ 2, by ring⟩
