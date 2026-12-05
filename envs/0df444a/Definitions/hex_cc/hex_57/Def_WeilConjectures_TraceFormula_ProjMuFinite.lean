-- Prove2me | Definitions.hex_cc.hex_57.Def_WeilConjectures_TraceFormula_ProjMuFinite
-- name    : WeilConjectures_TraceFormula_ProjMuFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:29:20.401139+00:00
-- url     : https://prove2.me/theorems/cc57213b-7eb7-579f-b400-beaf4000a530
-- title:
--   Evaluation of coordinate vectors as polynomials
-- statement:
--   `evW M x` $=(1,x,\dots,x^M)$; sums $\sum_j y^jv_j$ are evaluations of the polynomial with coefficients $v$; differences of invertible-difference elements stay invertible after pullback; intersections of preimages of affine opens in a fibre product over an affine base are affine.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_f6.Def_WeilConjectures_TraceFormula_ProjLinForm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluation of coordinate vectors as polynomials -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

section Eval

variable {A : Type*} [CommRing A]

lemma sum_pow_mul_eq_eval {n : ℕ} (y : A) (v : Fin n → A) :
    ∑ j : Fin n, y ^ (j : ℕ) * v j = (vecPoly v).eval y := by
  rw [vecPoly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, mul_comm]

lemma sum_pow_mul_coeff_eq_eval {n : ℕ} (y : A) (P : A[X]) (hP : P.natDegree ≤ n) :
    ∑ k : Fin (n + 1), y ^ (k : ℕ) * P.coeff k = P.eval y := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k * y ^ k)]
  simp only [mul_comm]

end Eval

variable {R : Type} [CommRing R]

/-- The vector `(1, x, x², …, x^M)`. -/
abbrev evW (M : ℕ) (x : R) : Fin (M + 1) → R := fun j ↦ x ^ (j : ℕ)

lemma pullR_evW_sum {T : Scheme.{0}} (F : T ⟶ Spec (.of R)) (V : T.Opens) {M : ℕ} (x : R)
    (c : Fin (M + 1) → Γ(T, V)) :
    ∑ j, pullR F V (evW M x j) * c j = ∑ j : Fin (M + 1), pullR F V x ^ (j : ℕ) * c j := by
  simp only [pullR, evW, map_pow]

lemma isUnit_pullR_sub {T : Scheme.{0}} (F : T ⟶ Spec (.of R)) (V : T.Opens) {r s : R}
    (h : IsUnit (r - s)) : IsUnit (pullR F V r - pullR F V s) := by
  have e : pullR F V r - pullR F V s = pullR F V (r - s) := by simp only [pullR, map_sub]
  rw [e]
  exact h.map ((F.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom)

variable {N : ℕ}

lemma isAffineOpen_fst_inf_snd {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) [IsAffine S]
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) := by
  have : IsAffine U := hU
  have : IsAffine V := hV
  let p : pullback (U.ι ≫ f) (V.ι ≫ g) ⟶ pullback f g :=
    pullback.map _ _ _ _ U.ι V.ι (𝟙 S) (by simp) (by simp)
  convert! isAffineOpen_opensRange p
  ext1
  simp [p, Scheme.Pullback.range_map]

end WeilConjectures.TraceFormula.Proj


