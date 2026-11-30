-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w119
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.843646+00:00
-- url     : https://prove2.me/submissions/65464b9a-dc7e-479b-8ad0-f51a8fe9cd30

import Definitions.hex_1e.hex_43.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w119

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W119 = true := by decide +kernel
