-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w180
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.560236+00:00
-- url     : https://prove2.me/submissions/09a84d8c-487a-48fa-92a3-c6ab257121fc

import Definitions.hex_c0.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w180

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W180 = true := by decide +kernel
