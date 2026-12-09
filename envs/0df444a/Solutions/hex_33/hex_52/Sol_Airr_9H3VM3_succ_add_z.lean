-- Prove2me | solution 1 for Airr_9H3VM3.succ_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:57:40.966836+00:00
-- url     : https://prove2.me/submissions/8dcccb01-33c6-444b-9da7-8dd7e2a1d78f

theorem solution (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ m ihm => exact congrArg (· + 1) ihm
