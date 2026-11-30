-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:51:10.16138+00:00
-- url     : https://prove2.me/submissions/76609a17-27ea-4049-b8e4-afa56324f45f

import Definitions.hex_78.hex_bf.Def_PinwheelDensity_ExactRange_Cert_m4D9_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W12 = true := by decide +kernel
