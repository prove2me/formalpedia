-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:00:25.552545+00:00
-- url     : https://prove2.me/submissions/8b9e0805-8015-4356-b64d-e065187d515e

import Definitions.hex_0d.hex_1d.Def_PinwheelDensity_ExactRange_Cert_m5D8_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W12 = true := by decide +kernel
