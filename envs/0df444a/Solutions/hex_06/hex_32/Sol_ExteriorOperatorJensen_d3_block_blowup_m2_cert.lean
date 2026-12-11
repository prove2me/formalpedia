-- Prove2me | solution 1 for ExteriorOperatorJensen.d3_block_blowup_m2_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:04:50.440039+00:00
-- url     : https://prove2.me/submissions/9e4585cc-0cf3-4b9b-a650-3ac37576fd77

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution : 81 * 8 > 9 * 64 ∧ 81 * 3 < 4 * 64 := by
  decide
