-- Prove2me | solution 2 for CrissCrossDeletion.T18_quaternary_n9_breakthrough_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:32:54.086426+00:00
-- url     : https://prove2.me/submissions/09b2ade7-7e95-4a34-a3cb-10b531968e2a

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    77 * (2 * 7 * (8 * 8 * 9 + 7)) * 5 < 4 * npow 4 9 * 3 ∧
    2 * 7 * (8 * 8 * 8) * 10 > 4 * npow 4 7 := by
  decide
