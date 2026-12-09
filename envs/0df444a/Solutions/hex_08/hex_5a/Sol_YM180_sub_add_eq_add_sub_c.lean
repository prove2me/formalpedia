-- Prove2me | solution 1 for YM180.sub_add_eq_add_sub_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:40:46.98341+00:00
-- url     : https://prove2.me/submissions/63c6b96a-dc51-44d8-87d4-a619ee25f5cb

theorem solution {a b c : Nat} (h : c ≤ a) : (a - c) + b = (a + b) - c := by
  induction c generalizing a with
  | zero =>
    rw [Nat.sub_zero, Nat.sub_zero]
  | succ k ih =>
    cases a with
    | zero => cases h
    | succ a' =>
      rw [Nat.succ_sub_succ, Nat.succ_add, Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)
