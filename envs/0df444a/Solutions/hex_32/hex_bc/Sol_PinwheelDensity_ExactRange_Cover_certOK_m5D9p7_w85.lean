-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w85
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:27.788128+00:00
-- url     : https://prove2.me/submissions/ba09da8c-e784-4c8c-ac5d-98ff7b10a238

import Definitions.hex_4b.hex_8c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w85

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W85 = true := by decide +kernel
