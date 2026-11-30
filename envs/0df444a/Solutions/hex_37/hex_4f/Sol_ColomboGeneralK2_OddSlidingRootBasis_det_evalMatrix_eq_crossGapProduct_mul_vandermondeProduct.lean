-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_eq_crossGapProduct_mul_vandermondeProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:02.003405+00:00
-- url     : https://prove2.me/submissions/aca07dc1-359c-4fa5-a036-b80dd3ff686b

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Theorems.hex_ec.hex_af.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_evalMatrix_eq_crossGapProduct_mul_det_vandermonde

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution
    (q : ℕ) (A B : ℕ → R) (y : Fin q → R) :
    (evalMatrix q A B y).det = crossGapProduct q A B *
      ∏ i : Fin q, ∏ j ∈ Ioi i, (y j - y i) := by
  rw [det_evalMatrix_eq_crossGapProduct_mul_det_vandermonde,
    Matrix.det_vandermonde]
end ColomboGeneralK2.OddSlidingRootBasis
