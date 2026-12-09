-- Prove2me | solution 1 for YM180.add_lt_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:39:22.556026+00:00
-- url     : https://prove2.me/submissions/994d1ffa-a3ab-4194-9988-5cfddaabcbfc

theorem solution {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  induction c with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add]
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_lt_succ ih
