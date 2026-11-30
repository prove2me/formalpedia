-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval1_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:23.836421+00:00
-- url     : https://prove2.me/submissions/8a52bf2d-7ca5-42f0-b29a-a7727a072c4a

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (z : ℝ) : eval1 0 z = 0 := rfl
end FD1D.BellmanCertificate
