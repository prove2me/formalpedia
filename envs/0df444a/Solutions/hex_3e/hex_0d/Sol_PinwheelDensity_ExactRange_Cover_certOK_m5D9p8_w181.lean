-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w181
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.694062+00:00
-- url     : https://prove2.me/submissions/6cb7e2f1-ea17-4dac-892c-6d9fa12d60fc

import Definitions.hex_b3.hex_3e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w181

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W181 = true := by decide +kernel
