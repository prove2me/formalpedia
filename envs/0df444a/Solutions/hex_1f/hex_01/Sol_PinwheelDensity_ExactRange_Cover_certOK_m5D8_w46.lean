-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:30:15.419997+00:00
-- url     : https://prove2.me/submissions/588045fc-4d74-49ff-88df-8d07016b3736

import Definitions.hex_c0.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W46 = true := by decide +kernel
