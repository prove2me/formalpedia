-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T05_z_vanishing_criterion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:44:38.941639+00:00
-- url     : https://prove2.me/submissions/7de68d1c-c44f-4d19-add7-4034d98e0756

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w x : Nat) :
    zClosedForm w x = 0 ↔
      x = (x / (w - 1)) * (w - 1) ∨ (x / (w - 1) + 1) * (w - 2) ≤ x := by
  dsimp [zClosedForm]
  have hdiv : (w - 1) * (x / (w - 1)) + x % (w - 1) = x := Nat.div_add_mod x (w - 1)
  have hp_le : (x / (w - 1)) * (w - 1) ≤ x := by rw [Nat.mul_comm]; omega
  constructor
  · intro h0
    cases Nat.decLe (x - (x / (w - 1)) * (w - 1)) ((x / (w - 1) + 1) * (w - 2) - x) with
    | isTrue hle =>
      rw [Nat.min_eq_left hle] at h0
      exact Or.inl (by omega)
    | isFalse hgt =>
      rw [Nat.min_eq_right (by omega)] at h0
      exact Or.inr (by omega)
  · intro hor
    rcases hor with heq | hge
    · have : x - (x / (w - 1)) * (w - 1) = 0 := by omega
      rw [this]; exact Nat.zero_min _
    · have : (x / (w - 1) + 1) * (w - 2) - x = 0 := by omega
      rw [this]; exact Nat.min_zero _
