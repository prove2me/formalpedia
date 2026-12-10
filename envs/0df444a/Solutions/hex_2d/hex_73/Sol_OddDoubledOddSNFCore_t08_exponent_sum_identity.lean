-- Prove2me | solution 1 for OddDoubledOddSNFCore.t08_exponent_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:21:18.360205+00:00
-- url     : https://prove2.me/submissions/f6c3f3af-c652-4f70-a854-311fa573e1e4

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution (k : Nat) (hk : 2 ≤ k) :
    unitExpD2O k + twoExpD2O k + topExpD2O k = rankD2O k := by
  unfold unitExpD2O twoExpD2O topExpD2O rankD2O
  omega
