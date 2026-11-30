-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w167
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:14.497119+00:00
-- url     : https://prove2.me/submissions/77a00c72-982d-400a-a82a-362d30d0e908

import Definitions.hex_35.hex_d7.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w167

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W167 = true := by decide +kernel
