-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.219131+00:00
-- url     : https://prove2.me/submissions/bdcb7334-4218-4cf3-aa94-77cf55b9e264

import Definitions.hex_47.hex_80.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W14 = true := by decide +kernel
