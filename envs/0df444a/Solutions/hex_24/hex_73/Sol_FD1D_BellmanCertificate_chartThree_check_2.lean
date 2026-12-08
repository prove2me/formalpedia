-- Prove2me | solution 2 for FD1D.BellmanCertificate.chartThree_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:51.906479+00:00
-- url     : https://prove2.me/submissions/3a151a11-25de-4774-88d4-7876867aea79

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartThree = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
