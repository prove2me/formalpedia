-- Prove2me | solution 1 for Airr_911T00.pow2_ge_4d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:45:40.415575+00:00
-- url     : https://prove2.me/submissions/6857091e-e809-4834-bb6d-bed20f78c920

import Mathlib.Tactic

theorem solution (d : Nat) (hd : 4 ≤ d) : 4 * d ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega
