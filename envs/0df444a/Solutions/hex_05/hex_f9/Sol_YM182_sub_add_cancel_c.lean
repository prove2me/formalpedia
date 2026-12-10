-- Prove2me | solution 1 for YM182.sub_add_cancel_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:29:11.322616+00:00
-- url     : https://prove2.me/submissions/11a18ba7-65fd-4621-8e72-510d50059d76

theorem solution (a b : Nat) (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => cases h
    | succ a' =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih a' (Nat.le_of_succ_le_succ h))
