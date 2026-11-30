-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w165
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.486317+00:00
-- url     : https://prove2.me/submissions/27b5095f-fb09-47e0-92a6-a06a00c779de

import Definitions.hex_7e.hex_28.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w165

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W165 = true := by decide +kernel
