-- Prove2me | solution 1 for YM180.sub_add_cancel_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:38:48.822069+00:00
-- url     : https://prove2.me/submissions/60d4e637-e040-4645-8f6f-afe52e18eee8

theorem solution (n m : Nat) (h : m ≤ n) : (n - m) + m = n := by
  induction m generalizing n with
  | zero =>
    rw [Nat.sub_zero, Nat.add_zero]
  | succ k ih =>
    cases n with
    | zero => cases h
    | succ n' =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih n' (Nat.le_of_succ_le_succ h))
