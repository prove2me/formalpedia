-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:51.147034+00:00
-- url     : https://prove2.me/submissions/895012be-96da-460a-9d80-ca74c028e21d

import Definitions.hex_6c.hex_52.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW0 = true := by decide +kernel
