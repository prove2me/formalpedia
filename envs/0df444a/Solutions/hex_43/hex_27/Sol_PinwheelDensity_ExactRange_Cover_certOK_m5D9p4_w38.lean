-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:19.270905+00:00
-- url     : https://prove2.me/submissions/f9d0ea6f-a6b7-406b-be89-8f347091d3e8

import Definitions.hex_3d.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W38 = true := by decide +kernel
