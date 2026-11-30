-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:41.188634+00:00
-- url     : https://prove2.me/submissions/de94b851-280c-44be-97eb-12a3b27e6c7f

import Definitions.hex_7d.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W41 = true := by decide +kernel
