-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w148
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:34:58.022854+00:00
-- url     : https://prove2.me/submissions/22213840-3252-4ef6-af6f-798d1ba54bf6

import Definitions.hex_63.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w148

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W148 = true := by decide +kernel
