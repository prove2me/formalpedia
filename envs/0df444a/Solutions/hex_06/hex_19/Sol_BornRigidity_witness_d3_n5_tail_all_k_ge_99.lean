-- Prove2me | solution 1 for BornRigidity.witness_d3_n5_tail_all_k_ge_99
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:37:06.9359+00:00
-- url     : https://prove2.me/submissions/fbe65a73-f875-41ad-a3bc-9372e6aa25ba

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution (k : Nat) (hk : k >= 99) :
    4 * 75361000 * (k + 1) > 45 * 666931953 := by
  omega
