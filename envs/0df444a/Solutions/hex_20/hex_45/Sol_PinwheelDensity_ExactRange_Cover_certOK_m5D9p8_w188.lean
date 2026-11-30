-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w188
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:28.172234+00:00
-- url     : https://prove2.me/submissions/22429470-131f-4d7c-98cc-92151eb56f81

import Definitions.hex_57.hex_3b.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w188

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W188 = true := by decide +kernel
