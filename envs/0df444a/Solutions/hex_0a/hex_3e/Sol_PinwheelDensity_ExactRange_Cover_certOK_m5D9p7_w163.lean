-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w163
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:45.543559+00:00
-- url     : https://prove2.me/submissions/32c7b658-45fa-4cc5-a7ff-99f5918baa34

import Definitions.hex_19.hex_2f.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w163

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W163 = true := by decide +kernel
