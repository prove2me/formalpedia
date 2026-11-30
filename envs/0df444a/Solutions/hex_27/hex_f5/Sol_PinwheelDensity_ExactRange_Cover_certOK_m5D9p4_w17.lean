-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:12.489142+00:00
-- url     : https://prove2.me/submissions/9e6c8805-1b95-4df8-af73-40d0c306b991

import Definitions.hex_e9.hex_62.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W17 = true := by decide +kernel
