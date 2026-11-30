-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w71
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:17:42.451453+00:00
-- url     : https://prove2.me/submissions/e27cd706-34b7-48da-a164-9c6dfe3235ee

import Definitions.hex_3d.hex_85.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w71

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W71 = true := by decide +kernel
