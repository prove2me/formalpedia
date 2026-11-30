-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:18:56.046653+00:00
-- url     : https://prove2.me/submissions/4e999af2-5c6c-4fe7-aace-7359a1b78cd9

import Definitions.hex_a7.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W30 = true := by decide +kernel
