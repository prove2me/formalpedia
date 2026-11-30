-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_twelve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:14:56.695087+00:00
-- url     : https://prove2.me/submissions/3f16728c-4396-443b-b70d-eac5e817b1d4

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) :
    eval3 (12 : Poly3) u v z = 12 := by
  change
    eval3 (DPoly.const (DPoly.const (DPoly.const (12 : ℤ)))) u v z = 12
  norm_num [eval3, eval2, eval1, DPoly.eval, DPoly.const,
    DPoly.evalCoeffs]
end FD1D.BellmanCertificate
