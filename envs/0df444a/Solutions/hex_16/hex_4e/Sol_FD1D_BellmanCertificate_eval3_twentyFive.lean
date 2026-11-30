-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_twentyFive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:01:58.696312+00:00
-- url     : https://prove2.me/submissions/2293ffcf-ff5c-4fcd-b34e-fea32bf8a4c0

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) :
    eval3 (25 : Poly3) u v z = 25 := by
  change
    eval3 (DPoly.const (DPoly.const (DPoly.const (25 : ℤ)))) u v z = 25
  norm_num [eval3, eval2, eval1, DPoly.eval, DPoly.const,
    DPoly.evalCoeffs]
end FD1D.BellmanCertificate
