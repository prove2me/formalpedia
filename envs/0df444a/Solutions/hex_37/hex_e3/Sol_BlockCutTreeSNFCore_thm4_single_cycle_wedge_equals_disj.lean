-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm4_single_cycle_wedge_equals_disj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:48:34.923286+00:00
-- url     : https://prove2.me/submissions/90b22dd0-9b53-4e20-8f53-00b956e3f65d

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem solution (b : Nat) (hb : 2 <= b) :
    (b + 1) + (b - 1) = 2 * b := by
  omega
