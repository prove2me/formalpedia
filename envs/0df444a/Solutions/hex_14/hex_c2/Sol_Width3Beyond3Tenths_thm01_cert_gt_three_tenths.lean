-- Prove2me | solution 1 for Width3Beyond3Tenths.thm01_cert_gt_three_tenths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:25:03.094136+00:00
-- url     : https://prove2.me/submissions/b7416676-d44b-4a3e-854d-676eb58a0f13

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution : (15221 : Int) * 10 > 3 * 50000 := by omega
