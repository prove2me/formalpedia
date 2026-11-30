-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.det_coefficientMatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:15.813714+00:00
-- url     : https://prove2.me/submissions/e452524a-dde3-4b5c-81a8-04bfe62c0e46

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Theorems.hex_71.hex_c9.Thm_ColomboGeneralK2_OddSlidingRootBasis_slidingRoot_monic
import Theorems.hex_02.hex_4c.Thm_ColomboGeneralK2_OddSlidingRootBasis_slidingRoot_natDegree
section
open scoped BigOperators
open Finset Matrix Polynomial
namespace ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
omit [Nontrivial R] in
private theorem slidingRoot_succ_sub_castSucc {n : ℕ}
    (A B : ℕ → R) (j : Fin n) :
    slidingRoot (n + 1) A B j.succ - slidingRoot (n + 1) A B j.castSucc =
      C (A (j + 1) - B j) * slidingRoot n (fun k ↦ A (k + 1)) B j := by
  classical
  simp only [slidingRoot, Fin.val_succ, Fin.val_castSucc]
  rw [Finset.prod_range_succ,
    Finset.prod_eq_prod_Ico_succ_bot (show (j : ℕ) + 1 < n + 1 by omega)]
  have hshift :
      (∏ h ∈ Ico ((j : ℕ) + 1) n, (X - C (A (h + 1)))) =
        ∏ h ∈ Ico ((j : ℕ) + 2) (n + 1), (X - C (A h)) := by
    rw [Finset.prod_Ico_add' (f := fun h ↦ X - C (A h))
      (a := (j : ℕ) + 1) (b := n) (c := 1)]
  rw [hshift]
  simp only [map_sub]
  ring
private theorem coefficientMatrix_last_row (n : ℕ) (A B : ℕ → R)
    (v : Fin (n + 1)) :
    coefficientMatrix (n + 1) A B (Fin.last n) v = 1 := by
  rw [coefficientMatrix, Matrix.of_apply]
  have h := (slidingRoot_monic (n + 1) A B v).coeff_natDegree
  simpa [slidingRoot_natDegree] using h
private theorem det_coefficientMatrix_succ (n : ℕ) (A B : ℕ → R) :
    (coefficientMatrix (n + 1) A B).det =
      (-1 : R) ^ n *
        (∏ j : Fin n, (A ((j : ℕ) + 1) - B j)) *
          (coefficientMatrix n (fun k ↦ A (k + 1)) B).det := by
  classical
  let M := coefficientMatrix (n + 1) A B
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    .of fun i ↦ Fin.cases (M i 0) (fun j ↦ M i j.succ - M i j.castSucc)
  have hdet : M.det = W.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (B := W) (c := fun _ ↦ 1)
    · intro i
      simp [W]
    · intro i j
      simp [W]
  have hWdet : W.det =
      (-1 : R) ^ n * (W.submatrix Fin.castSucc Fin.succ).det := by
    rw [Matrix.det_succ_row W (Fin.last n), Finset.sum_eq_single 0 _ (by simp)]
    · simp [W, M, coefficientMatrix_last_row]
    · intro j _ hj
      obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
      simp [W, M, coefficientMatrix_last_row]
  have hminor : W.submatrix Fin.castSucc Fin.succ =
      .of fun i j : Fin n ↦
        (A ((j : ℕ) + 1) - B j) *
          coefficientMatrix n (fun k ↦ A (k + 1)) B i j := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, W, Fin.cases_succ]
    simp only [M, coefficientMatrix, Matrix.of_apply]
    rw [← coeff_sub, slidingRoot_succ_sub_castSucc]
    rw [coeff_C_mul]
    simp
  change M.det = _
  rw [hdet, hWdet, hminor, Matrix.det_mul_row]
  ring
omit [Nontrivial R] in
private theorem crossGapProduct_succ (n : ℕ) (A B : ℕ → R) :
    crossGapProduct (n + 1) A B =
      (∏ j : Fin n, (B j - A ((j : ℕ) + 1))) *
        crossGapProduct n (fun k ↦ A (k + 1)) B := by
  classical
  calc
    crossGapProduct (n + 1) A B =
        ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) (n + 1), (B i - A j) := by
      rw [crossGapProduct, Finset.prod_range_succ]
      simp
    _ = ∏ i ∈ range n,
          ((B i - A (i + 1)) * ∏ j ∈ Ico (i + 2) (n + 1), (B i - A j)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.prod_eq_prod_Ico_succ_bot (by simpa using hi)]
    _ = (∏ i ∈ range n, (B i - A (i + 1))) *
          ∏ i ∈ range n, ∏ j ∈ Ico (i + 2) (n + 1), (B i - A j) := by
      rw [Finset.prod_mul_distrib]
    _ = (∏ j : Fin n, (B j - A ((j : ℕ) + 1))) *
          crossGapProduct n (fun k ↦ A (k + 1)) B := by
      rw [Finset.prod_range]
      congr 1
      rw [crossGapProduct]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.prod_Ico_add' (f := fun j ↦ B i - A j)
        (a := i + 1) (b := n) (c := 1)]
section Ordered
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
end Ordered
end
end ColomboGeneralK2.OddSlidingRootBasis
end

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution (q : ℕ) (A B : ℕ → R) :
    (coefficientMatrix q A B).det = crossGapProduct q A B := by
  induction q generalizing A B with
  | zero => simp [coefficientMatrix, crossGapProduct]
  | succ n ih =>
      rw [det_coefficientMatrix_succ, ih, crossGapProduct_succ]
      simp_rw [show ∀ j : Fin n,
        A ((j : ℕ) + 1) - B j = -(B j - A ((j : ℕ) + 1)) by intro j; ring]
      rw [Finset.prod_neg]
      simp only [Finset.card_univ, Fintype.card_fin]
      ring_nf
      rw [show n * 2 = 2 * n by omega, pow_mul]
      simp
end ColomboGeneralK2.OddSlidingRootBasis
