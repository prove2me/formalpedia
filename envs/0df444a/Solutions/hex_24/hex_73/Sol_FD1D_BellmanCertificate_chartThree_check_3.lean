-- Prove2me | solution 3 for FD1D.BellmanCertificate.chartThree_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:19.909995+00:00
-- url     : https://prove2.me/submissions/1894f236-69b5-4e2f-a7fc-13b3216e036f

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartThree = true := by
  first | rfl | decide
