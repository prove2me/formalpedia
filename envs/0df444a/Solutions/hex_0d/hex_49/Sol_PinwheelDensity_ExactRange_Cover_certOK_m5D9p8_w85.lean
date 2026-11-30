-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w85
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.92639+00:00
-- url     : https://prove2.me/submissions/7db3b076-d38e-46c0-b960-d736d5c5c057

import Definitions.hex_8b.hex_4c.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w85

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W85 = true := by decide +kernel
