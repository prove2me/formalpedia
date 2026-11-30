-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w76
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:33:49.284867+00:00
-- url     : https://prove2.me/submissions/225b067a-d94e-4c77-92a5-438ab3a45428

import Definitions.hex_dd.hex_11.Def_PinwheelDensity_ExactRange_Cert_m5D8_w76

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W76 = true := by decide +kernel
