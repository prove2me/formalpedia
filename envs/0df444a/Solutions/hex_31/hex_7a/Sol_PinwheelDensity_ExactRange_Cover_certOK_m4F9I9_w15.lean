-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:45.192915+00:00
-- url     : https://prove2.me/submissions/6a103285-9751-4b27-826d-5cb36dc2910f

import Definitions.hex_39.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W15 = true := by decide +kernel
