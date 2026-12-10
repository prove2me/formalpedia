-- Prove2me | solution 1 for OddDoubledOddSNFCore.t16_det_arrowhead_magnitude
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:23:07.626735+00:00
-- url     : https://prove2.me/submissions/a20ddf40-32b4-4abc-8566-dbd703e6f84d

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution (k : Nat) (hk : 2 ≤ k) :
    (2 ^ (2 * k - 3)) * topInvarD2O k = (2 ^ (2 * k - 2)) * (2 * k - 1) := by
  unfold topInvarD2O
  have h1 : 2 ^ (2 * k - 2) = 2 ^ (2 * k - 3) * 2 := by
    have hexp : 2 * k - 2 = (2 * k - 3) + 1 := by omega
    rw [hexp, Nat.pow_succ]
  rw [h1, Nat.mul_assoc, Nat.mul_comm 2 (2 * k - 1)]
