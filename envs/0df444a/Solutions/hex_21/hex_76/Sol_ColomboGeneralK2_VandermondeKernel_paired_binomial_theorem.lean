-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.paired_binomial_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:39.930929+00:00
-- url     : https://prove2.me/submissions/5adc337b-2e8f-4d13-95ac-e7f7ff91d9d7

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Theorems.hex_19.hex_2a.Thm_ColomboGeneralK2_VandermondeKernel_sum_antiDiagonalPairs
import Theorems.hex_49.hex_ed.Thm_ColomboGeneralK2_VandermondeKernel_neg_one_pow_antiDiagonal_complement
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
theorem _root_.solution (m : Nat) (a b : K) :
    (∑ t : Fin (m + 2), binomialWeight m t *
      (a ^ (t : Nat) * b ^ (2 * m + 3 - (t : Nat)) -
        a ^ (2 * m + 3 - (t : Nat)) * b ^ (t : Nat))) =
      (b - a) ^ (2 * m + 3) := by
  let summand : Fin (2 * m + 4) → K := fun j ↦
    (-a) ^ (j : Nat) * b ^ (2 * m + 3 - (j : Nat)) *
      (Nat.choose (2 * m + 3) (j : Nat) : K)
  calc
    (∑ t : Fin (m + 2), binomialWeight m t *
      (a ^ (t : Nat) * b ^ (2 * m + 3 - (t : Nat)) -
        a ^ (2 * m + 3 - (t : Nat)) * b ^ (t : Nat))) =
        ∑ j : Fin (2 * m + 4), summand j := by
      rw [sum_antiDiagonalPairs]
      apply Fintype.sum_congr
      intro t
      have ht : (t : Nat) ≤ 2 * m + 3 := by omega
      simp only [summand, pairedColumn_zero, pairedColumn_one]
      rw [neg_pow a (t : Nat),
        neg_pow a (2 * m + 3 - (t : Nat)),
        neg_one_pow_antiDiagonal_complement,
        Nat.sub_sub_self ht, Nat.choose_symm ht]
      simp only [binomialWeight]
      ring
    _ = (b - a) ^ (2 * m + 3) := by
      have hbin := add_pow (-a) b (2 * m + 3)
      rw [show -a + b = b - a by ring] at hbin
      rw [← Fin.sum_univ_eq_sum_range] at hbin
      simpa [summand, show 2 * m + 3 + 1 = 2 * m + 4 by omega] using hbin.symm
end ColomboGeneralK2.VandermondeKernel
