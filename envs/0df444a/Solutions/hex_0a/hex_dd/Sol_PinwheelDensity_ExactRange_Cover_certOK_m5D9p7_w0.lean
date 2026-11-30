-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:41.552379+00:00
-- url     : https://prove2.me/submissions/5cf931d3-3c12-4c59-9cd1-ff4af182eff1

import Definitions.hex_f2.hex_4f.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W0 = true := by decide +kernel
