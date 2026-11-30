-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:25.533184+00:00
-- url     : https://prove2.me/submissions/6e092764-00cb-4a86-8d11-22b6f9af2552

import Definitions.hex_c9.hex_41.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W21 = true := by decide +kernel
