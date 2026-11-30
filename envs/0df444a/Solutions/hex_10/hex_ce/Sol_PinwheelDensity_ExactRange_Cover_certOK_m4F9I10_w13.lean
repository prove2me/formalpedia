-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:59:00.314133+00:00
-- url     : https://prove2.me/submissions/33b40a8d-b973-41c0-b413-9c096751bc55

import Definitions.hex_72.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W13 = true := by decide +kernel
