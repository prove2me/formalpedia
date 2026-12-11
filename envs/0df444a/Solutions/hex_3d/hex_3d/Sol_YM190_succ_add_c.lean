-- Prove2me | solution 1 for YM190.succ_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:47:28.51922+00:00
-- url     : https://prove2.me/submissions/8edaf3e9-b959-4ecd-965c-76a337403299

theorem solution (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
