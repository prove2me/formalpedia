-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w209
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.070134+00:00
-- url     : https://prove2.me/submissions/0c314aa1-8e9f-47c9-be0e-ff10f57c8a20

import Definitions.hex_f4.hex_e9.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w209

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W209 = true := by decide +kernel
