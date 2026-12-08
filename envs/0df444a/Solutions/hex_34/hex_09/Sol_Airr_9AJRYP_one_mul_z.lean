-- Prove2me | solution 1 for Airr_9AJRYP.one_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:14:46.874317+00:00
-- url     : https://prove2.me/submissions/6bfb09c6-82f0-448d-a90a-a5606e3c3b0b

theorem solution (a : Nat) : 1 * a = a := by
  induction a with
  | zero => rfl
  | succ m ihm => exact congrArg (· + 1) ihm
