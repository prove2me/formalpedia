-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w140
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:14.402297+00:00
-- url     : https://prove2.me/submissions/d7c3b10b-57d0-4f72-813b-2f8bf4117a59

import Definitions.hex_41.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w140

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W140 = true := by decide +kernel
