-- Prove2me | solution 1 for Airr_9X9R25.hyp_dim_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:30:30.502183+00:00
-- url     : https://prove2.me/submissions/a4371af8-6f94-4594-8b97-e2f188e8b1b0

import Theorems.hex_42.hex_58.Thm_Airr_9X9R25_pow2_ge_4

open Airr_9X9R25

theorem solution (a d n : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 4 ≤ n) :
    17 ≤ a + 2 ^ d * n := by
  have hp : 4 ≤ 2 ^ d := pow2_ge_4 d hd
  have hN : 16 ≤ 2 ^ d * n := Nat.mul_le_mul hp hn
  omega
