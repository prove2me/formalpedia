-- Prove2me | solution 1 for FD1D.BellmanCertificate.chartThree_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:42.18856+00:00
-- url     : https://prove2.me/submissions/11463578-f09b-4f78-bd06-b7b1844ac06c

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace FD1D.BellmanCertificate
theorem _root_.solution : allNonnegative3 chartThree = true := by
  decide +kernel
end FD1D.BellmanCertificate
