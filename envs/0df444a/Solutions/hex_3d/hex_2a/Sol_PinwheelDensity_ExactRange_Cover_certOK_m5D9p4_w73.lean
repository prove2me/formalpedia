-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w73
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.015139+00:00
-- url     : https://prove2.me/submissions/0ecd3124-9508-4a50-9c4c-e536b67ec1bb

import Definitions.hex_ab.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w73

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W73 = true := by decide +kernel
