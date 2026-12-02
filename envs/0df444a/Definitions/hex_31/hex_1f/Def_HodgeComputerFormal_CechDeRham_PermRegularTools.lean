-- Prove2me | Definitions.hex_31.hex_1f.Def_HodgeComputerFormal_CechDeRham_PermRegularTools
-- name    : HodgeComputerFormal_CechDeRham_PermRegularTools
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:03:02.409436+00:00
-- url     : https://prove2.me/theorems/311f9daf-06e9-5810-9a35-70495d3b91e6
-- title:
--   HodgeComputer definitions: CechDeRham PermRegularTools
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PermRegularTools` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PermRegularTools.lean

import Definitions.hex_43.hex_14.Def_HodgeComputerFormal_CechDeRham_PermRegular_Core
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

set_option autoImplicit false

noncomputable section

open scoped BigOperators Polynomial

namespace HodgeComputer.CechDeRham

universe u v

section MatrixBasis

/-- Given a basis `e` of `M` over a commutative ring `R`, any family `v : Fin n → M` obtained
from `e` by a matrix `mat` with unit determinant is again a basis of `M`. -/
def basis_of_matrix_det_isUnit {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (e : Module.Basis (Fin n) R M) (v : Fin n → M)
    (mat : Matrix (Fin n) (Fin n) R) (hdet : IsUnit mat.det)
    (hv : ∀ i, v i = ∑ j, mat i j • e j) : Module.Basis (Fin n) R M := by
  let u : Rˣ := hdet.unit
  have hu : (u : R) = mat.det := hdet.unit_spec
  let invMat : Matrix (Fin n) (Fin n) R := (↑u⁻¹ : R) • mat.adjugate
  have hmulL : invMat * mat = 1 := by
    change ((↑u⁻¹ : R) • mat.adjugate) * mat = 1
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← hu, Units.inv_mul, one_smul]
  have hmulR : mat * invMat = 1 := by
    change mat * ((↑u⁻¹ : R) • mat.adjugate) = 1
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← hu, Units.inv_mul, one_smul]
  let toFun : M →ₗ[R] M := e.constr R v
  let invFun : M →ₗ[R] M := e.constr R (fun i => ∑ j, invMat i j • e j)
  have hleft : toFun.comp invFun = LinearMap.id := by
    refine e.ext fun i => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, Module.Basis.constr_basis,
      map_sum, map_smul]
    simp_rw [hv, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hsum : ∀ k : Fin n, (∑ j : Fin n, (invMat i j * mat j k) • e k) =
        (1 : Matrix (Fin n) (Fin n) R) i k • e k := fun k => by
      rw [← Finset.sum_smul]
      have hentry : ∑ j : Fin n, invMat i j * mat j k = (invMat * mat) i k := rfl
      rw [hentry, hmulL]
    simp only [hsum, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hright : invFun.comp toFun = LinearMap.id := by
    refine e.ext fun i => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, Module.Basis.constr_basis]
    rw [hv, map_sum]
    simp only [map_smul, Module.Basis.constr_basis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hsum : ∀ k : Fin n, (∑ j : Fin n, (mat i j * invMat j k) • e k) =
        (1 : Matrix (Fin n) (Fin n) R) i k • e k := fun k => by
      rw [← Finset.sum_smul]
      have hentry : ∑ j : Fin n, mat i j * invMat j k = (mat * invMat) i k := rfl
      rw [hentry, hmulR]
    simp only [hsum, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  exact e.map (LinearEquiv.ofLinearMap toFun invFun hleft hright)

lemma basis_of_matrix_det_isUnit_apply {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (e : Module.Basis (Fin n) R M) (v : Fin n → M)
    (mat : Matrix (Fin n) (Fin n) R) (hdet : IsUnit mat.det)
    (hv : ∀ i, v i = ∑ j, mat i j • e j) (i : Fin n) :
    basis_of_matrix_det_isUnit e v mat hdet hv i = v i := by
  unfold basis_of_matrix_det_isUnit
  simp only [Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap, Module.Basis.constr_basis]

/-- A lower-triangular matrix with unit diagonal entries has unit determinant. -/
lemma isUnit_det_of_lowerTriangular {R : Type u} [CommRing R] {n : ℕ}
    (mat : Matrix (Fin n) (Fin n) R) (htri : ∀ i j : Fin n, i < j → mat i j = 0)
    (hdiag : ∀ i : Fin n, IsUnit (mat i i)) : IsUnit mat.det := by
  have hlt : mat.IsLowerTriangular := fun i j hij => htri i j hij
  rw [Matrix.det_of_isLowerTriangular mat hlt]
  exact Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
    (fun i _ => hdiag i)

/-- Specialization of `basis_of_matrix_det_isUnit` to lower-triangular matrices with unit
diagonal (`mat i j = 0` for `i < j`). -/
def basis_of_lowerTriangular {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (e : Module.Basis (Fin n) R M) (v : Fin n → M)
    (mat : Matrix (Fin n) (Fin n) R) (htri : ∀ i j : Fin n, i < j → mat i j = 0)
    (hdiag : ∀ i : Fin n, IsUnit (mat i i)) (hv : ∀ i, v i = ∑ j, mat i j • e j) :
    Module.Basis (Fin n) R M :=
  basis_of_matrix_det_isUnit e v mat (isUnit_det_of_lowerTriangular mat htri hdiag) hv

lemma basis_of_lowerTriangular_apply {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (e : Module.Basis (Fin n) R M) (v : Fin n → M)
    (mat : Matrix (Fin n) (Fin n) R) (htri : ∀ i j : Fin n, i < j → mat i j = 0)
    (hdiag : ∀ i : Fin n, IsUnit (mat i i)) (hv : ∀ i, v i = ∑ j, mat i j • e j) (i : Fin n) :
    basis_of_lowerTriangular e v mat htri hdiag hv i = v i :=
  basis_of_matrix_det_isUnit_apply e v mat _ hv i

/-- An upper-triangular matrix with unit diagonal entries has unit determinant. -/
lemma isUnit_det_of_upperTriangular {R : Type u} [CommRing R] {n : ℕ}
    (mat : Matrix (Fin n) (Fin n) R) (htri : ∀ i j : Fin n, j < i → mat i j = 0)
    (hdiag : ∀ i : Fin n, IsUnit (mat i i)) : IsUnit mat.det := by
  have hut : mat.IsUpperTriangular := fun i j hij => htri i j hij
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
    (fun i _ => hdiag i)

/-- Specialization of `basis_of_matrix_det_isUnit` to upper-triangular matrices with unit
diagonal (`mat i j = 0` for `j < i`). -/
def basis_of_upperTriangular {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (e : Module.Basis (Fin n) R M) (v : Fin n → M)
    (mat : Matrix (Fin n) (Fin n) R) (htri : ∀ i j : Fin n, j < i → mat i j = 0)
    (hdiag : ∀ i : Fin n, IsUnit (mat i i)) (hv : ∀ i, v i = ∑ j, mat i j • e j) :
    Module.Basis (Fin n) R M :=
  basis_of_matrix_det_isUnit e v mat (isUnit_det_of_upperTriangular mat htri hdiag) hv

lemma basis_of_upperTriangular_apply {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (e : Module.Basis (Fin n) R M) (v : Fin n → M)
    (mat : Matrix (Fin n) (Fin n) R) (htri : ∀ i j : Fin n, j < i → mat i j = 0)
    (hdiag : ∀ i : Fin n, IsUnit (mat i i)) (hv : ∀ i, v i = ∑ j, mat i j • e j) (i : Fin n) :
    basis_of_upperTriangular e v mat htri hdiag hv i = v i :=
  basis_of_matrix_det_isUnit_apply e v mat _ hv i

end MatrixBasis

/-- Bundled permanence and triangular regularity theorems from PermRegularTools. -/
structure PermRegularToolsBundle : Prop where
  ringEquiv :
    ∀ {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
      {c : ℕ} {t : Fin c → A}, IsPermRegular A t → IsPermRegular B (e ∘ t)
  map_of_basis :
    ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
      {ι : Type v} (_b : Module.Basis ι A B) {c : ℕ} {t : Fin c → A},
      IsPermRegular A t → IsPermRegular B (algebraMap A B ∘ t)
  localization :
    ∀ {A : Type u} [CommRing A] (M : Submonoid A)
      (B : Type u) [CommRing B] [Algebra A B] [IsLocalization M B]
      {c : ℕ} {t : Fin c → A}, IsPermRegular A t →
      IsPermRegular B (algebraMap A B ∘ t)
  of_isRegular :
    ∀ {A : Type u} [CommRing A] {a : A}, IsRegular a → IsPermRegular A ![a]
  of_ne_zero :
    ∀ {A : Type u} [CommRing A] [IsDomain A] {a : A}, a ≠ 0 → IsPermRegular A ![a]
  mem_ideal_map_C_iff :
    ∀ {A : Type u} [CommRing A] (I : Ideal A) (q : A[X]),
      q ∈ Ideal.map Polynomial.C I ↔ ∀ n : ℕ, q.coeff n ∈ I
  mem_ideal_map_C_iff_map_eq_zero :
    ∀ {A : Type u} [CommRing A] (I : Ideal A) (q : A[X]),
      q ∈ Ideal.map Polynomial.C I ↔ q.map (Ideal.Quotient.mk I) = 0
  mem_span_sup_map_C_iff_dvd :
    ∀ {A : Type u} [CommRing A] (I : Ideal A) (p q : A[X]),
      q ∈ Ideal.span {p} ⊔ Ideal.map Polynomial.C I ↔
        p.map (Ideal.Quotient.mk I) ∣ q.map (Ideal.Quotient.mk I)
  snoc_monic :
    ∀ {A : Type u} [CommRing A] {c : ℕ} {t : Fin c → A}, IsPermRegular A t →
      ∀ {p : A[X]}, p.Monic → IsPermRegular A[X] (Fin.snoc (fun i => Polynomial.C (t i)) p)
  snoc_cube :
    ∀ {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
      {c : ℕ} {t : Fin c → A} {h : A}, IsPermRegular A (Fin.snoc t h) →
      ∀ {u : R}, u ^ 3 = -(algebraMap A R h) →
      ∀ (b : Module.Basis (Fin 3) A R), (∀ k : Fin 3, b k = ![1, u, u ^ 2] k) →
      IsPermRegular R (Fin.snoc (fun i => algebraMap A R (t i)) u)
  of_coprime_mul :
    ∀ {A : Type u} [CommRing A] [IsDomain A] {a b : A}, a ≠ 0 → b ≠ 0 →
      (∀ x y : A, a * x = b * y → b ∣ x) → IsPermRegular A ![a, b]
  of_isRelPrime :
    ∀ {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
      {a b : A}, a ≠ 0 → b ≠ 0 → IsRelPrime a b → IsPermRegular A ![a, b]

end HodgeComputer.CechDeRham


