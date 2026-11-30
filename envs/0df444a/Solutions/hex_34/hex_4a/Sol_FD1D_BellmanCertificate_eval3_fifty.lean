-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_fifty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:19:25.988831+00:00
-- url     : https://prove2.me/submissions/8793f37e-173a-4652-a470-ea36bb8493fe

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) :
    eval3 (50 : Poly3) u v z = 50 := by
  change
    eval3 (DPoly.const (DPoly.const (DPoly.const (50 : ℤ)))) u v z = 50
  norm_num [eval3, eval2, eval1, DPoly.eval, DPoly.const,
    DPoly.evalCoeffs]
end FD1D.BellmanCertificate
