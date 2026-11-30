-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:31.843271+00:00
-- url     : https://prove2.me/submissions/54b08e98-ff6f-4592-85f8-aeff19f9abf0

import Definitions.hex_78.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W47 = true := by decide +kernel
