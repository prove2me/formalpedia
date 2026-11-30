-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w61
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.581486+00:00
-- url     : https://prove2.me/submissions/c81ab727-3917-466d-b325-5e4e7a90634f

import Definitions.hex_2b.hex_2c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w61

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W61 = true := by decide +kernel
