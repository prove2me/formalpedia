-- Prove2me | solution 1 for CrissCrossDeletion.T16_binary_n18_breakthrough_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:32:20.861233+00:00
-- url     : https://prove2.me/submissions/04cb2d7d-c277-4df0-b216-5853c2a30244

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution :
    311 * (2 * 16 * (17 * 17 + 3)) * 10 < 13 * npow 2 18 * 9 ∧
    2 * 16 * (17 * 17 * 17) * 19 > 45 * npow 2 16 := by
  decide
