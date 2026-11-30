-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.686212+00:00
-- url     : https://prove2.me/submissions/d8f2871b-f217-465e-8d83-c22dabd77eb2

import Definitions.hex_39.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW41 = true := by decide +kernel
