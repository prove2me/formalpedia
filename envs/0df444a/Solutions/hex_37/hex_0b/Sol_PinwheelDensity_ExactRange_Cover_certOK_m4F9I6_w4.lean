-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.745269+00:00
-- url     : https://prove2.me/submissions/277cfda4-9527-4879-ae5f-604d269389f2

import Definitions.hex_44.hex_95.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W4 = true := by decide +kernel
