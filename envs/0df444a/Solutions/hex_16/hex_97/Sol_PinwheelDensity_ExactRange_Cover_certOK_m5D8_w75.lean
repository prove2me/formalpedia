-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w75
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:37:41.004665+00:00
-- url     : https://prove2.me/submissions/51a2fc4e-b2a9-4024-bf0a-a6303070ef05

import Definitions.hex_24.hex_3b.Def_PinwheelDensity_ExactRange_Cert_m5D8_w75

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W75 = true := by decide +kernel
