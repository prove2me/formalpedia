-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w139
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:08.714117+00:00
-- url     : https://prove2.me/submissions/11fa99a0-9c75-47e8-ab55-93e311f957c7

import Definitions.hex_5d.hex_29.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w139

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W139 = true := by decide +kernel
