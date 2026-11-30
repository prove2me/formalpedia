-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:36.013424+00:00
-- url     : https://prove2.me/submissions/3a240501-5295-4a49-878b-857a25e636e6

import Definitions.hex_22.hex_5f.Def_PinwheelDensity_ExactRange_Cert_m4D9_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W2 = true := by decide +kernel
