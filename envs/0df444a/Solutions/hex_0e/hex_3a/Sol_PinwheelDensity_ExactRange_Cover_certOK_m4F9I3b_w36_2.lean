-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.7245+00:00
-- url     : https://prove2.me/submissions/48833b4f-92a7-4ec8-aade-f021cfe0f7e8

import Definitions.hex_44.hex_80.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW36 = true := by decide +kernel
