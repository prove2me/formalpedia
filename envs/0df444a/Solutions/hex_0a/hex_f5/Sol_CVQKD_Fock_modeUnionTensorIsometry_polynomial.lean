-- Prove2me | solution 1 for CVQKD.Fock.modeUnionTensorIsometry_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:24.896127+00:00
-- url     : https://prove2.me/submissions/ef15eee3-1ed9-44f6-a738-a28e6b412fde

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Theorems.hex_03.hex_22.Thm_CVQKD_Fock_modeUnionTensorIsometry_ket

noncomputable section

/-! Concrete product-coordinate embedding of the algebraic Hilbert tensor product.
No completeness or surjectivity of the algebraic tensor product is asserted. -/
open scoped TensorProduct
open CVQKD
open CVQKD.Fock
variable {ι κ : Type*}
variable {M N : Type*}
variable [DecidableEq M] [DecidableEq N]

theorem solution (p : MvPolynomial M ℂ) (q : MvPolynomial N ℂ) :
    modeUnionTensorIsometry (polynomialVector p ⊗ₜ[ℂ] polynomialVector q) =
      polynomialVector (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, TensorProduct.add_tmul, add_mul, hp, hr]
  | monomial d a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr =>
      simp only [map_add, TensorProduct.tmul_add, mul_add, hq, hr]
    | monomial e b =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul, ← Finsupp.sumElim_eq_add,
        polynomialVector_monomial, polynomialVector_monomial, polynomialVector_monomial,
        TensorProduct.smul_tmul_smul, map_smul,
        modeUnionTensorIsometry_ket, occupationWeight_sumElim]
      push_cast
      congr 1
      ring
