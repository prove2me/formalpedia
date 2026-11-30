-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.100837+00:00
-- url     : https://prove2.me/submissions/50ed0ec9-e80f-49e4-bd33-7cbaff0f6630

import Definitions.hex_6c.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W16 = true := by decide +kernel
