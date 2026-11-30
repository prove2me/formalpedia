-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w112
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:32:43.183168+00:00
-- url     : https://prove2.me/submissions/d3f532ad-e2b2-4cd7-9dcd-8e082593aebd

import Definitions.hex_5b.hex_5e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w112

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W112 = true := by decide +kernel
