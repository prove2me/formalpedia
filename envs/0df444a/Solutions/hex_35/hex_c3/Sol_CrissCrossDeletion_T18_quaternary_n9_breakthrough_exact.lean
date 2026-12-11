-- Prove2me | solution 1 for CrissCrossDeletion.T18_quaternary_n9_breakthrough_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:32:30.330512+00:00
-- url     : https://prove2.me/submissions/53117aff-45c5-445d-949c-e447f505f03f

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    77 * (2 * 7 * (8 * 8 * 9 + 7)) * 5 < 4 * npow 4 9 * 3 ∧
    2 * 7 * (8 * 8 * 8) * 10 > 4 * npow 4 7 := by
  refine ⟨?_, ?_⟩ <;> simp [npow]
