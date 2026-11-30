-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w109
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:57.311209+00:00
-- url     : https://prove2.me/submissions/f77d6c9f-16ca-4efe-b3d7-a694e8ee6f9c

import Definitions.hex_5b.hex_57.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w109

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W109 = true := by decide +kernel
