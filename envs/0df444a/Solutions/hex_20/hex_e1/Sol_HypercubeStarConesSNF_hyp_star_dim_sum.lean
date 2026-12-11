-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_dim_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:18:53.256475+00:00
-- url     : https://prove2.me/submissions/cbbb1d59-462b-49cf-9021-74db7ff728fd

import Theorems.hex_ae.hex_31.Thm_HypercubeStarConesSNF_mul_le_mul_both
import Theorems.hex_ab.hex_e4.Thm_HypercubeStarConesSNF_pow2_ge_4

open HypercubeStarConesSNF

theorem solution (a d m : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    13 ≤ a + 2 ^ d * (m + 1) := by
  have h2d : 4 ≤ 2 ^ d := pow2_ge_4 d hd
  have hmul : 12 ≤ 2 ^ d * (m + 1) := mul_le_mul_both h2d (by omega : 3 ≤ m + 1)
  omega
