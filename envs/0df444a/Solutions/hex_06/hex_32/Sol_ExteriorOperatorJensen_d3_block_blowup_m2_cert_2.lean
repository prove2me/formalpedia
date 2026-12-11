-- Prove2me | solution 2 for ExteriorOperatorJensen.d3_block_blowup_m2_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:10:33.751321+00:00
-- url     : https://prove2.me/submissions/82fcd9a8-387d-4f3e-b94f-4bdad3306944

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution : 81 * 8 > 9 * 64 ∧ 81 * 3 < 4 * 64 := by decide
