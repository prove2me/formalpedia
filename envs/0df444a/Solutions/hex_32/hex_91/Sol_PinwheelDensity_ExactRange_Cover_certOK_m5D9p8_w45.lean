-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.043004+00:00
-- url     : https://prove2.me/submissions/63dc6d36-6772-4559-9155-a3e95e84ea66

import Definitions.hex_8f.hex_d2.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W45 = true := by decide +kernel
