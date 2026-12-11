-- Prove2me | solution 1 for Airr_9X9R25.hyp_d_quot_eps0_no_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:32:08.032846+00:00
-- url     : https://prove2.me/submissions/77c934d5-4017-4375-89bb-663ba06bf3fb

import Theorems.hex_53.hex_6c.Thm_Airr_9X9R25_quot_eps0_no_collapse_from_bound
import Theorems.hex_c5.hex_c9.Thm_Airr_9X9R25_three_d_plus_5_le_4pow2

open Airr_9X9R25

theorem solution (a d n k : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 4 ≤ n)
    (hk : k ≤ 3 * d + 2) :
    2 * (a - 1) * (2 * (2 ^ d * n) - 2 - k) ≠ a * (2 ^ d * n) := by
  have h1 : 3 * d + 5 ≤ 2 ^ d * 4 := three_d_plus_5_le_4pow2 d hd
  have h2 : 2 ^ d * 4 ≤ 2 ^ d * n := Nat.mul_le_mul_left (2 ^ d) hn
  exact quot_eps0_no_collapse_from_bound a k (2 ^ d * n) ha (by omega)
