-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:32.063344+00:00
-- url     : https://prove2.me/submissions/0632088c-5b5a-4cc7-bb10-95de89fc19a1

import Definitions.hex_ef.hex_3e.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W9 = true := by decide +kernel
