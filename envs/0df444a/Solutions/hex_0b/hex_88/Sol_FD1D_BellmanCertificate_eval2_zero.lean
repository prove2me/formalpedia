-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval2_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:56:25.542076+00:00
-- url     : https://prove2.me/submissions/f415abb2-f84f-4cec-a4fc-b6c74b99bcb2

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (v z : ℝ) : eval2 0 v z = 0 := rfl
end FD1D.BellmanCertificate
