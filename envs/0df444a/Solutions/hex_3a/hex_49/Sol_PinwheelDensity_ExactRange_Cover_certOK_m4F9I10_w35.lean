-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:12.71875+00:00
-- url     : https://prove2.me/submissions/ebde610d-9181-43b1-bfc2-7470052a0165

import Definitions.hex_f8.hex_db.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W35 = true := by decide +kernel
