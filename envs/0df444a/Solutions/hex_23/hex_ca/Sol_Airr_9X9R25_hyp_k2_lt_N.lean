-- Prove2me | solution 1 for Airr_9X9R25.hyp_k2_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:30:47.625284+00:00
-- url     : https://prove2.me/submissions/65f77967-c3c5-4a50-8d3b-74aa38752be7

import Theorems.hex_87.hex_58.Thm_Airr_9X9R25_three_d_plus_2_lt_4pow2

open Airr_9X9R25

theorem solution (d n : Nat) (hd : 2 ≤ d) (hn : 4 ≤ n) :
    3 * d + 2 < 2 ^ d * n := by
  have h1 : 3 * d + 2 < 2 ^ d * 4 := three_d_plus_2_lt_4pow2 d hd
  have h2 : 2 ^ d * 4 ≤ 2 ^ d * n := Nat.mul_le_mul_left (2 ^ d) hn
  omega
