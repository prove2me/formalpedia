-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w90
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:20:02.137922+00:00
-- url     : https://prove2.me/submissions/7273f5cb-154a-45ad-aa71-d711eaedf9a0

import Definitions.hex_0d.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w90

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W90 = true := by decide +kernel
