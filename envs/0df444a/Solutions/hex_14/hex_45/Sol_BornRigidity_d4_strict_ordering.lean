-- Prove2me | solution 1 for BornRigidity.d4_strict_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:35:20.649652+00:00
-- url     : https://prove2.me/submissions/355acf83-79ca-4b5f-8b2d-d8ae40119a56

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution :
    8 * 5 < 14 * 3 ∧
    14 * 7340032 < 22018975 * 5 ∧
    22018975 * 5 < 16 * 7340032 := by
  omega
