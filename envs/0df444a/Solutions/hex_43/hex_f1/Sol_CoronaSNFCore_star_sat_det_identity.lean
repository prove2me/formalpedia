-- Prove2me | solution 1 for CoronaSNFCore.star_sat_det_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:05:05.82953+00:00
-- url     : https://prove2.me/submissions/17bfda1a-2812-47dc-b4f1-89446d7964d5

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (k : Nat) (hk : 3 <= k) :
    2 ^ (k - 3) * (2 * (k + 1)) = 2 ^ (k - 2) * (k + 1) := by
  have hpow : k - 2 = (k - 3) + 1 := by omega
  rw [hpow, Nat.pow_succ, Nat.mul_assoc]
