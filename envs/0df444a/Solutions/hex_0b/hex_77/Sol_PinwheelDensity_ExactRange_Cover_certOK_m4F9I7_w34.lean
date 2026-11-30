-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:14.402135+00:00
-- url     : https://prove2.me/submissions/3d65f5e6-11ee-42ff-8452-fe84bf73a244

import Definitions.hex_5d.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W34 = true := by decide +kernel
