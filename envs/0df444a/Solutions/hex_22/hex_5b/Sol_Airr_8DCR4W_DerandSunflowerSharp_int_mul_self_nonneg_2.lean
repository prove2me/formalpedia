-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.int_mul_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:33:48.337997+00:00
-- url     : https://prove2.me/submissions/275ad191-bb4f-45a3-b82d-e61da4e9d23a

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [hneg, Int.neg_mul_neg]
    exact Int.mul_nonneg (Int.natCast_nonneg (n + 1)) (Int.natCast_nonneg (n + 1))
