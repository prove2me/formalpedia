-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.powerMatrix_mul_rawKernelMatrix_transpose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:18:49.633447+00:00
-- url     : https://prove2.me/submissions/8c957b47-2d84-431e-8fab-92cdc3cc12ed

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Theorems.hex_e4.hex_3a.Thm_ColomboGeneralK2_VandermondeKernel_shiftedRootPolynomial_monic
import Theorems.hex_54.hex_96.Thm_ColomboGeneralK2_VandermondeKernel_shiftedRootPolynomial_natDegree_lt
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat)
    (x : Fin (2 * m) → K) :
    powerMatrix m x * (rawKernelMatrix m x)ᵀ = 0 := by
  ext i a
  rw [Matrix.mul_apply]
  change (∑ j : Fin (2 * m + 4),
    x i ^ (j : Nat) * (shiftedRootPolynomial m x a).coeff (j : Nat)) = 0
  simp_rw [mul_comm (x i ^ (_ : Nat))]
  have hpdeg : shiftedRootPolynomial m x a ∈ Polynomial.degreeLT K (2 * m + 4) :=
    Polynomial.mem_degreeLT.mpr <|
      (natDegree_lt_iff_degree_lt (shiftedRootPolynomial_monic m x a).ne_zero).mp
        (shiftedRootPolynomial_natDegree_lt m x a)
  have heval := Polynomial.eval_eq_sum_degreeLTEquiv hpdeg (x i)
  simpa [Polynomial.degreeLTEquiv, shiftedRootPolynomial_eval_root] using heval.symm
end ColomboGeneralK2.VandermondeKernel
