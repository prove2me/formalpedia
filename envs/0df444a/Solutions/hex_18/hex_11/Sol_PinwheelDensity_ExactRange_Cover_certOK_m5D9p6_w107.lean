-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w107
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.712133+00:00
-- url     : https://prove2.me/submissions/155b00ed-564b-4106-a565-07e76413eb47

import Definitions.hex_f9.hex_0e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w107

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W107 = true := by decide +kernel
