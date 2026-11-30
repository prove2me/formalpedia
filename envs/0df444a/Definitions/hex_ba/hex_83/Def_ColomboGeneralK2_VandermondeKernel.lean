-- Prove2me | Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
-- name    : ColomboGeneralK2_VandermondeKernel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:29:52.416173+00:00
-- url     : https://prove2.me/theorems/ba835e87-fd91-440d-ad87-b055a595bd87
-- title:
--   Vandermonde Kernel
-- statement:
--   Definitions and structural lemmas for Vandermonde Kernel, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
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
namespace ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
def powerMatrix (m : Nat) (x : Fin (2 * m) → K) :
    Matrix (Fin (2 * m)) (Fin (2 * m + 4)) K :=
  fun i j ↦ x i ^ (j : Nat)
def rootPolynomial (m : Nat) (x : Fin (2 * m) → K) : K[X] :=
  ∏ i : Fin (2 * m), (X - C (x i))
def shiftedRootPolynomial (m : Nat) (x : Fin (2 * m) → K) (a : Fin 4) : K[X] :=
  X ^ (a : Nat) * rootPolynomial m x
def rawKernelMatrix (m : Nat) (x : Fin (2 * m) → K) :
    Matrix (Fin 4) (Fin (2 * m + 4)) K :=
  fun a j ↦ (shiftedRootPolynomial m x a).coeff (j : Nat)
def lowColumn (m : Nat) : Fin (2 * m) → Fin (2 * m + 4) :=
  Fin.castLE (Nat.le_add_right (2 * m) 4)
def highColumn (m : Nat) (a : Fin 4) : Fin (2 * m + 4) :=
  ⟨2 * m + a, by omega⟩
theorem rootPolynomial_monic (m : Nat) (x : Fin (2 * m) → K) :
    (rootPolynomial m x).Monic := by
  classical
  simp only [rootPolynomial]
  exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (x i)
@[simp]
theorem rootPolynomial_natDegree (m : Nat) (x : Fin (2 * m) → K) :
    (rootPolynomial m x).natDegree = 2 * m := by
  classical
  simp [rootPolynomial]
@[simp]
theorem rootPolynomial_eval_root (m : Nat) (x : Fin (2 * m) → K)
    (i : Fin (2 * m)) :
    (rootPolynomial m x).eval (x i) = 0 := by
  classical
  simp only [rootPolynomial, Polynomial.eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
@[simp]
theorem shiftedRootPolynomial_eval_root (m : Nat) (x : Fin (2 * m) → K)
    (a : Fin 4) (i : Fin (2 * m)) :
    (shiftedRootPolynomial m x a).eval (x i) = 0 := by
  simp [shiftedRootPolynomial, Polynomial.eval_mul]
def rawHighBlock (m : Nat) (x : Fin (2 * m) → K) : Matrix (Fin 4) (Fin 4) K :=
  (rawKernelMatrix m x).submatrix id (highColumn m)
@[simp]
theorem rawHighBlock_diagonal (m : Nat) (x : Fin (2 * m) → K) (a : Fin 4) :
    rawHighBlock m x a a = 1 := by
  rw [rawHighBlock, Matrix.submatrix_apply]
  simp only [id_eq, rawKernelMatrix, shiftedRootPolynomial, highColumn]
  rw [coeff_X_pow_mul']
  split_ifs with h
  · have hsub : 2 * m + (a : Nat) - (a : Nat) = 2 * m := by omega
    rw [hsub, ← rootPolynomial_natDegree m x]
    exact (rootPolynomial_monic m x).coeff_natDegree
  · exfalso
    apply h
    omega
theorem rawHighBlock_above (m : Nat) (x : Fin (2 * m) → K)
    {a b : Fin 4} (hab : a < b) :
    rawHighBlock m x a b = 0 := by
  rw [rawHighBlock, Matrix.submatrix_apply]
  simp only [id_eq, rawKernelMatrix, shiftedRootPolynomial, highColumn]
  rw [coeff_X_pow_mul']
  split_ifs with h
  · apply coeff_eq_zero_of_natDegree_lt
    rw [rootPolynomial_natDegree]
    omega
  · rfl
theorem rawHighBlock_lowerTriangular (m : Nat) (x : Fin (2 * m) → K) :
    (rawHighBlock m x).BlockTriangular OrderDual.toDual := by
  intro a b hab
  exact rawHighBlock_above m x hab
@[simp]
theorem det_rawHighBlock (m : Nat) (x : Fin (2 * m) → K) :
    (rawHighBlock m x).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (rawHighBlock_lowerTriangular m x)]
  simp
def normalizedKernelMatrix (m : Nat) (x : Fin (2 * m) → K) :
    Matrix (Fin 4) (Fin (2 * m + 4)) K :=
  (rawHighBlock m x)⁻¹ * rawKernelMatrix m x
def pairedColumn (m : Nat) (t : Fin (m + 2)) (side : Fin 2) : Fin (2 * m + 4) :=
  if side = 0 then
    ⟨t, by omega⟩
  else
    ⟨2 * m + 3 - t, by omega⟩
@[simp]
theorem pairedColumn_zero (m : Nat) (t : Fin (m + 2)) :
    pairedColumn m t 0 = ⟨t, by omega⟩ := by
  simp [pairedColumn]
@[simp]
theorem pairedColumn_one (m : Nat) (t : Fin (m + 2)) :
    pairedColumn m t 1 = ⟨2 * m + 3 - t, by omega⟩ := by
  simp [pairedColumn]
theorem pairedColumn_injective (m : Nat) :
    Function.Injective
      (fun p : Fin (m + 2) × Fin 2 ↦ pairedColumn m p.1 p.2) := by
  rintro ⟨t, side⟩ ⟨u, side'⟩ h
  have hside : side = side' := by
    apply Fin.ext
    fin_cases side <;> fin_cases side' <;>
      simp [pairedColumn] at h ⊢ <;> omega
  subst side'
  have ht : t = u := by
    apply Fin.ext
    fin_cases side <;> simp [pairedColumn] at h ⊢ <;> omega
  exact Prod.ext ht rfl
theorem pairedColumn_surjective (m : Nat) :
    Function.Surjective
      (fun p : Fin (m + 2) × Fin 2 ↦ pairedColumn m p.1 p.2) := by
  intro j
  by_cases hj : (j : Nat) < m + 2
  · refine ⟨(⟨j, hj⟩, 0), ?_⟩
    apply Fin.ext
    simp [pairedColumn]
  · refine ⟨(⟨2 * m + 3 - (j : Nat), by omega⟩, 1), ?_⟩
    apply Fin.ext
    simp [pairedColumn]
    omega
theorem pairedColumn_bijective (m : Nat) :
    Function.Bijective
      (fun p : Fin (m + 2) × Fin 2 ↦ pairedColumn m p.1 p.2) :=
  ⟨pairedColumn_injective m, pairedColumn_surjective m⟩
def antiDiagonalPairEquiv (m : Nat) :
    Fin (m + 2) × Fin 2 ≃ Fin (2 * m + 4) :=
  Equiv.ofBijective
    (fun p : Fin (m + 2) × Fin 2 ↦ pairedColumn m p.1 p.2)
    (pairedColumn_bijective m)
def Xpair (m : Nat) (x : Fin (2 * m) → K) :
    Fin (m + 2) → Fin (2 * m) → Fin 2 → K :=
  fun t row side ↦ powerMatrix m x row (pairedColumn m t side)
def rawYpair (m : Nat) (x : Fin (2 * m) → K) :
    Fin (m + 2) → Fin 4 → Fin 2 → K :=
  fun t row side ↦ rawKernelMatrix m x row (pairedColumn m t side)
def normalizedYpair (m : Nat) (x : Fin (2 * m) → K) :
    Fin (m + 2) → Fin 4 → Fin 2 → K :=
  fun t row side ↦ normalizedKernelMatrix m x row (pairedColumn m t side)
def binomialWeight (m : Nat) (t : Fin (m + 2)) : K :=
  (-1 : K) ^ (t : Nat) * (Nat.choose (2 * m + 3) (t : Nat) : K)
def selectedPairedColumn (m : Nat) (pairs : List.Vector (Fin (m + 2)) 2) :
    Fin 4 → Fin (2 * m + 4) :=
  fun col ↦
    let qside := (ColomboGeneralK2.pairColumnEquiv 2).symm col
    pairedColumn m (pairs.get qside.1) qside.2
abbrev LowHighIndex (m : Nat) := Fin (2 * m) ⊕ Fin 4
def naturalColumnEquiv (m : Nat) : LowHighIndex m ≃ Fin (2 * m + 4) :=
  finSumFinEquiv
def horizontalBlocks {rows low high : Type*}
    (L : Matrix rows low K) (H : Matrix rows high K) :
    Matrix rows (low ⊕ high) K :=
  fun i col ↦ Sum.elim (L i) (H i) col
def naturalPowerMatrix (m : Nat) (x : Fin (2 * m) → K) :
    Matrix (Fin (2 * m)) (LowHighIndex m) K :=
  (powerMatrix m x).submatrix id (naturalColumnEquiv m)
def naturalNormalizedKernelMatrix (m : Nat) (x : Fin (2 * m) → K) :
    Matrix (Fin 4) (LowHighIndex m) K :=
  (normalizedKernelMatrix m x).submatrix id (naturalColumnEquiv m)
def vandermondeBlock (m : Nat) (x : Fin (2 * m) → K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  (powerMatrix m x).submatrix id (lowColumn m)
def highPowerBlock (m : Nat) (x : Fin (2 * m) → K) :
    Matrix (Fin (2 * m)) (Fin 4) K :=
  (powerMatrix m x).submatrix id (highColumn m)
def kernelLowBlock (m : Nat) (x : Fin (2 * m) → K) :
    Matrix (Fin 4) (Fin (2 * m)) K :=
  (normalizedKernelMatrix m x).submatrix id (lowColumn m)
def vandermondeProduct (m : Nat) (x : Fin (2 * m) → K) : K :=
  ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (x j - x i)
end
end ColomboGeneralK2.VandermondeKernel


