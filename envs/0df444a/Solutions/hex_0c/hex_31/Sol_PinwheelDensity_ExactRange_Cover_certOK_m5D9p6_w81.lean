-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w81
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:00.775231+00:00
-- url     : https://prove2.me/submissions/392a080b-aab6-4f97-9164-f4b48257d746

import Definitions.hex_39.hex_af.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w81

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W81 = true := by decide +kernel
