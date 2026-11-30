-- Prove2me | solution 1 for FD1D.bellmanPolynomial_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:39.194091+00:00
-- url     : https://prove2.me/submissions/eaeb4a1a-1b80-47d7-b059-c9e7e79a42a5

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Theorems.hex_2f.hex_be.Thm_FD1D_bellmanPolynomial_nonnegative_closed

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {s r v : ℝ}
    (hs : 0 ≤ s) (hrLower : -s < r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2) :
    0 ≤ bellmanPolynomial s r v :=
  bellmanPolynomial_nonnegative_closed hs hrLower.le hrUpper hv hvUpper
end FD1D
