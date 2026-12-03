-- Prove2me | solution 1 for GaussToomCook.proposition_9_1_det
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:50:44.976672+00:00
-- url     : https://prove2.me/submissions/08a8fe33-f128-494e-a195-95e3b5c479d0

import Mathlib
import Definitions.hex_b8.hex_bc.Def_GaussToomCook_Nr

open GaussToomCook

/-- Coordinates of `ℤ[i]` as a `ℤ`-module. -/
noncomputable def gaussCoordEquiv : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp [zsmul_eq_mul]
  left_inv z := by simp
  right_inv f := by ext i; fin_cases i <;> simp

noncomputable def gaussBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun gaussCoordEquiv

instance : Module.Free ℤ GaussianInt := Module.Free.of_basis gaussBasis
instance : Module.Finite ℤ GaussianInt := Module.Finite.of_basis gaussBasis

lemma gauss_algebra_norm (z : GaussianInt) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det gaussBasis, Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, gaussBasis, gaussCoordEquiv, Zsqrtd.norm]

lemma card_quot_gauss (p : GaussianInt) :
    Nat.card (GaussianInt ⧸ Ideal.span ({p} : Set GaussianInt)) = Nr p := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
    gauss_algebra_norm, Nr]

lemma prod_eq_zero_of_pair {K : Type*} [CommRing K] {n : ℕ} (v w : Fin n → K) {i j : Fin n}
    (hij : i ≠ j) (h : v j * w i - v i * w j = 0) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j * w i - v i * w j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) h)
  · refine Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_)
    linear_combination -h

theorem solution {n : ℕ} (T : Fin n → GaussianInt × GaussianInt) (p : GaussianInt)
    (hp : Prime p) (hn : Nr p + 2 ≤ n) :
    p ∣ (Matrix.projVandermonde (fun t => (T t).1) (fun t => (T t).2)).det := by
  set I := Ideal.span ({p} : Set GaussianInt)
  haveI : I.IsMaximal :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp |>.isMaximal (by simpa [I] using hp.ne_zero)
  letI : Field (GaussianInt ⧸ I) := Ideal.Quotient.field I
  have hcard : Nat.card (GaussianInt ⧸ I) = Nr p := card_quot_gauss p
  have hpos : Nr p ≠ 0 := by
    simpa [Nr, Zsqrtd.norm_eq_zero_iff (by norm_num : (-1:ℤ) < 0)] using hp.ne_zero
  haveI : Finite (GaussianInt ⧸ I) := Nat.finite_of_card_ne_zero (hcard ▸ hpos)
  letI : Fintype (GaussianInt ⧸ I) := Fintype.ofFinite _
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
  set a : Fin n → GaussianInt ⧸ I := fun t => Ideal.Quotient.mk I (T t).1
  set b : Fin n → GaussianInt ⧸ I := fun t => Ideal.Quotient.mk I (T t).2
  have hmap : (Ideal.Quotient.mk I).mapMatrix
      (Matrix.projVandermonde (fun t => (T t).1) (fun t => (T t).2)) =
      Matrix.projVandermonde a b := by
    ext i j; simp [Matrix.projVandermonde, Matrix.rectVandermonde, a, b]
  rw [hmap, Matrix.det_projVandermonde]
  classical
  let g : Fin n → Option (GaussianInt ⧸ I) := fun t => if b t = 0 then none else some (a t / b t)
  have hlt : Fintype.card (Option (GaussianInt ⧸ I)) < Fintype.card (Fin n) := by
    rw [Fintype.card_option, Fintype.card_fin, Fintype.card_eq_nat_card, hcard]; omega
  obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  refine prod_eq_zero_of_pair a b hij ?_
  simp only [g] at hg
  by_cases hi : b i = 0 <;> by_cases hj : b j = 0 <;> simp [hi, hj] at hg
  · simp [hi, hj]
  · field_simp at hg
    linear_combination -hg
