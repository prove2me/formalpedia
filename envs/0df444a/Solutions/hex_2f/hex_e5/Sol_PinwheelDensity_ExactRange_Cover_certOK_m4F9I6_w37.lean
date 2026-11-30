-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:22.422438+00:00
-- url     : https://prove2.me/submissions/2831c66e-f032-4a08-9d9b-30ee677add7c

import Definitions.hex_6e.hex_13.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W37 = true := by decide +kernel
