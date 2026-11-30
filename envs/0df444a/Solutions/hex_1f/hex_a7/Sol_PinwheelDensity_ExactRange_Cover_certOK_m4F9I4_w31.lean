-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.064405+00:00
-- url     : https://prove2.me/submissions/cac2a4dc-3f26-4b3f-b870-bd394be44f67

import Definitions.hex_08.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W31 = true := by decide +kernel
