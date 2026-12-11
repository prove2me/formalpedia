-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm31_int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:30:05.21567+00:00
-- url     : https://prove2.me/submissions/89c6d088-7382-428f-9609-4afdb3dbfe37

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (a : Int) (n : Nat) (ha : 0 ≤ a) : 0 ≤ a ^ n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih ha
