-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w117
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:37.790365+00:00
-- url     : https://prove2.me/submissions/840232cd-04cf-40b0-9995-61cf706daceb

import Definitions.hex_4c.hex_8c.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w117

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW117 = true := by decide +kernel
