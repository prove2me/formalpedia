-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:49.843136+00:00
-- url     : https://prove2.me/submissions/cab6f594-4484-46b6-8933-0f96bb8d791c

import Definitions.hex_be.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W31 = true := by decide +kernel
