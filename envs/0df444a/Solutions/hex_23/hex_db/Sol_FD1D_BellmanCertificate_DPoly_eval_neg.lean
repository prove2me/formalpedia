-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.eval_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:56.431888+00:00
-- url     : https://prove2.me/submissions/b0929a98-a217-47b6-b0f9-38b29933a9ae

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_a9.hex_34.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_neg

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution [Neg R] [CommRing S]
    (f : R → S) (hfneg : ∀ a, f (-a) = -f a)
    (x : S) (p : DPoly R) :
    eval f x (neg p) = -eval f x p := by
  exact evalCoeffs_neg f hfneg x p.coeffs
end FD1D.BellmanCertificate.DPoly
