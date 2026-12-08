-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm3_two_cycle_strict_inequality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:48:18.420283+00:00
-- url     : https://prove2.me/submissions/a782bd2b-8f9d-42f6-a910-1eb4aacf6106

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR
import Theorems.hex_63.hex_79.Thm_BlockCutTreeSNFCore_thm3_two_cycle_gram_gap

open BlockCutTreeSNFCore

theorem solution (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    3 * (a * b) + a + b - 1 < 4 * (a * b) := by
  have hgap := thm3_two_cycle_gram_gap a b ha hb
  have hpos : 0 < (a - 1) * (b - 1) := Nat.mul_pos (by omega) (by omega)
  omega
