-- Prove2me | solution 1 for YM180.add_le_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:39:45.384426+00:00
-- url     : https://prove2.me/submissions/55bcd1f0-a422-47e3-8a4c-72594412af98

theorem solution {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction c with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add]
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_le_succ ih
