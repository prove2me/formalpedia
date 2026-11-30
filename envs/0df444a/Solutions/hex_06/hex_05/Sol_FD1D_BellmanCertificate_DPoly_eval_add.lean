-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.eval_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:29.361119+00:00
-- url     : https://prove2.me/submissions/a8be04ad-9b62-421a-8116-ca0af2acbeb0

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_19.hex_4e.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_add

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution [Zero R] [Add R] [CommRing S]
    (f : R → S) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b)
    (x : S) (p q : DPoly R) :
    eval f x (add p q) = eval f x p + eval f x q := by
  exact evalCoeffs_add f hf0 hfadd x p.coeffs q.coeffs
end FD1D.BellmanCertificate.DPoly
