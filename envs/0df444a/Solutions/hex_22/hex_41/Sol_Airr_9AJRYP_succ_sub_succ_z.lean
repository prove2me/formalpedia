-- Prove2me | solution 1 for Airr_9AJRYP.succ_sub_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:14:10.628356+00:00
-- url     : https://prove2.me/submissions/285f53d3-e279-413e-bd67-535f3fd7da3c

theorem solution (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ k _ => exact Nat.succ_sub_succ a (k + 1)
