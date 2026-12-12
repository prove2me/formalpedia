-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T04_universal_z_closed_form_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:44:22.259937+00:00
-- url     : https://prove2.me/submissions/f6413679-10bf-41e4-aea6-4abedc69b347

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M
import Theorems.hex_d2.hex_33.Thm_CoolingCodesOptimalBounds_T01_left_branch_monotone
import Theorems.hex_6f.hex_38.Thm_CoolingCodesOptimalBounds_T02_right_branch_monotone
import Theorems.hex_6a.hex_15.Thm_CoolingCodesOptimalBounds_T03_z_closed_form_attained

open CoolingCodesOptimalBounds

theorem solution (w x : Nat) (hw : 4 ≤ w) :
    (∀ q : Nat, zClosedForm w x ≤ intervalDist w q x) ∧
    (zClosedForm w x = intervalDist w (x / (w - 1)) x ∨
     zClosedForm w x = intervalDist w (x / (w - 1) + 1) x) := by
  constructor
  · intro q
    cases Nat.decLe q (x / (w - 1)) with
    | isTrue hle =>
      have hl := T01_left_branch_monotone w q x hw hle
      dsimp [zClosedForm]
      exact Nat.le_trans (Nat.min_le_left _ _) hl
    | isFalse hgt =>
      have hr := T02_right_branch_monotone w q x (by omega)
      dsimp [zClosedForm]
      exact Nat.le_trans (Nat.min_le_right _ _) hr
  · rw [T03_z_closed_form_attained w x hw]
    cases Nat.decLe (intervalDist w (x / (w - 1)) x) (intervalDist w (x / (w - 1) + 1) x) with
    | isTrue hle => exact Or.inl (Nat.min_eq_left hle)
    | isFalse hgt => exact Or.inr (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hgt)))
