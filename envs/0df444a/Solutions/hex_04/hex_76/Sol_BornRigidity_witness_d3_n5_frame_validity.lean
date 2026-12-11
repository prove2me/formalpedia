-- Prove2me | solution 1 for BornRigidity.witness_d3_n5_frame_validity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:36:50.163975+00:00
-- url     : https://prove2.me/submissions/63e3da44-c019-4d25-8d47-92016e0b4fb5

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution :
    witnessVecs.all (fun v => dot3 v v == 14) = true ∧
    witnessVecs.foldl (fun acc v => (acc.1 + v.1, acc.2.1 + v.2.1, acc.2.2 + v.2.2)) (0, 0, 0) == (0, 0, 0) ∧
    witnessPairDots.all (fun u => decide (u < 14)) = true ∧
    witnessPairDots.foldl (· + ·) 0 == -35 ∧
    witnessCTail == qNorm 666931953 75361000 := by
  decide
