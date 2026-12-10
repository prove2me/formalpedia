-- Prove2me | solution 1 for OddDoubledOddSNFCore.t09_top_invariant_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:21:29.871824+00:00
-- url     : https://prove2.me/submissions/8dea0a65-a811-47d9-8455-96a3c4236006

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution (k : Nat) (hk : 1 ≤ k) :
    topInvarD2O k = 4 * k - 2 := by
  unfold topInvarD2O
  omega
