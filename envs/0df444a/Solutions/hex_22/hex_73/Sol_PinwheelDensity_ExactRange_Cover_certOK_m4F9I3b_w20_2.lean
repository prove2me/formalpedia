-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.821538+00:00
-- url     : https://prove2.me/submissions/40f5d7eb-1bdc-4108-a404-4ce1bdbcd919

import Definitions.hex_01.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW20 = true := by decide +kernel
