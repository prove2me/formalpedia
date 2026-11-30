-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w143
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.533698+00:00
-- url     : https://prove2.me/submissions/7e1c0917-7317-4927-af71-fb800a75d65b

import Definitions.hex_6b.hex_2c.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w143

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W143 = true := by decide +kernel
