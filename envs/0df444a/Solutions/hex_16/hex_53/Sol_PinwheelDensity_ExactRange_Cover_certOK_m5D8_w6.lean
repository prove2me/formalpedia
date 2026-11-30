-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:54:58.816134+00:00
-- url     : https://prove2.me/submissions/6d00939d-51ea-4481-83e3-742864979d62

import Definitions.hex_49.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D8_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W6 = true := by decide +kernel
