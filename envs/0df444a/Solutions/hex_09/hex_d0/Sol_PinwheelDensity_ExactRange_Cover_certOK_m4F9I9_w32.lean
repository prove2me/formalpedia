-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:18:18.08361+00:00
-- url     : https://prove2.me/submissions/b8572c7d-8e31-46e1-95d7-d893846987db

import Definitions.hex_fa.hex_c4.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W32 = true := by decide +kernel
