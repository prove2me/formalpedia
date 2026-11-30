-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w93
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.716394+00:00
-- url     : https://prove2.me/submissions/487c1d62-2755-4e3f-9267-88869805dc97

import Definitions.hex_b8.hex_36.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w93

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W93 = true := by decide +kernel
