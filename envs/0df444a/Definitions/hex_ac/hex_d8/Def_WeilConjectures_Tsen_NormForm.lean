-- Prove2me | Definitions.hex_ac.hex_d8.Def_WeilConjectures_Tsen_NormForm
-- name    : WeilConjectures_Tsen_NormForm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:20.566258+00:00
-- url     : https://prove2.me/theorems/acd8c015-e0e0-5215-80cb-4a45588788f9
-- title:
--   The norm form of a polynomial over a finite field extension
-- statement:
--   Let $L/K$ be a finite field extension with basis $b$ (`bL`), and $F\in L[Y]$. `coordPoly F k` $\in K[Y]$ are the coordinates of $F$ in $b$; `normMatrix F` $=\sum_kc_k(F)\,M(b_k)$ (multiplication matrices) and `normPoly F` $=\det$ of it. Then $N(F)(y)=N_{L/K}(F(y))$ for $y\in K^\tau$, and $N(F)$ is homogeneous of degree $[L:K]\,d$ when $F$ is homogeneous of degree $d$.
-- source:
--   Standard (norm forms, as in the proof of Tsen's theorem). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm form of a polynomial over a finite field extension -/

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {τ : Type}

local notation "e" => Module.finrank K L

variable (K L) in

/-- A basis of `L` over `K`. -/
abbrev bL : Module.Basis (Fin e) K L := Module.finBasis K L

/-- The `k`-th coordinate of the coefficients of `F` in the basis. -/
def coordPoly (F : MvPolynomial τ L) (k : Fin e) : MvPolynomial τ K :=
  ∑ m ∈ F.support, monomial m ((bL K L).repr (coeff m F) k)

lemma coeff_coordPoly (F : MvPolynomial τ L) (k : Fin e) (m : τ →₀ ℕ) :
    coeff m (coordPoly F k) = (bL K L).repr (coeff m F) k := by
  classical
  rw [coordPoly, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero, Finsupp.zero_apply]

lemma isHomogeneous_coordPoly {F : MvPolynomial τ L} {d : ℕ} (hF : F.IsHomogeneous d)
    (k : Fin e) : (coordPoly F k).IsHomogeneous d := fun m hm ↦ hF fun h ↦ hm (by
  rw [coeff_coordPoly, h, map_zero, Finsupp.zero_apply])

lemma eval_coordPoly (F : MvPolynomial τ L) (y : τ → K) :
    ∑ k, eval y (coordPoly F k) • (bL K L) k = eval (fun t ↦ algebraMap K L (y t)) F := by
  classical
  have hl : ∀ k, eval y (coordPoly F k) =
      ∑ m ∈ F.support, (bL K L).repr (coeff m F) k * ∏ i ∈ m.support, y i ^ m i := fun k ↦ by
    simp [coordPoly, map_sum, eval_monomial, Finsupp.prod]
  rw [eval_eq]
  simp_rw [hl, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_comm _ (∏ i ∈ m.support, y i ^ m i), mul_smul]
  rw [← Finset.smul_sum, Module.Basis.sum_repr, Algebra.smul_def, map_prod, mul_comm]
  simp [map_pow]

/-- The matrix `∑ₖ cₖ(F) · M(bₖ)` of multiplication by `F`. -/
def normMatrix (F : MvPolynomial τ L) : Matrix (Fin e) (Fin e) (MvPolynomial τ K) :=
  ∑ k, coordPoly F k • (Algebra.leftMulMatrix (bL K L) ((bL K L) k)).map C

/-- The norm form `det (normMatrix F)`. -/
def normPoly (F : MvPolynomial τ L) : MvPolynomial τ K := (normMatrix F).det

lemma eval_normPoly (F : MvPolynomial τ L) (y : τ → K) :
    eval y (normPoly F) = Algebra.norm K (eval (fun t ↦ algebraMap K L (y t)) F) := by
  classical
  rw [normPoly, RingHom.map_det, Algebra.norm_eq_matrix_det (bL K L), ← eval_coordPoly F y,
    map_sum]
  congr 1
  ext i j
  simp [normMatrix, Matrix.sum_apply, RingHom.mapMatrix_apply]

lemma isHomogeneous_normMatrix {F : MvPolynomial τ L} {d : ℕ} (hF : F.IsHomogeneous d)
    (i j : Fin e) : (normMatrix (K := K) F i j).IsHomogeneous d := by
  simp only [normMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact IsHomogeneous.sum _ _ _ fun k _ ↦ by
    simpa using (isHomogeneous_coordPoly hF k).mul (isHomogeneous_C τ _)

lemma isHomogeneous_normPoly {F : MvPolynomial τ L} {d : ℕ} (hF : F.IsHomogeneous d) :
    (normPoly (K := K) F).IsHomogeneous (e * d) := by
  classical
  rw [normPoly, Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hp : (∏ i, normMatrix (K := K) F (σ i) i).IsHomogeneous (e * d) := by
    have := IsHomogeneous.prod (Finset.univ : Finset (Fin e)) (fun i ↦ normMatrix (K := K) F (σ i) i)
      (fun _ ↦ d) (fun i _ ↦ isHomogeneous_normMatrix hF (σ i) i)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using this
  rw [Units.smul_def, zsmul_eq_mul]
  simpa using (isHomogeneous_C τ (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)).mul hp

end WeilConjectures.Tsen


