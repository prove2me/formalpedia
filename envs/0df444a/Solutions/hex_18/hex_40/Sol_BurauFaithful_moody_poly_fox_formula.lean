-- Prove2me | solution 1 for BurauFaithful.moody_poly_fox_formula
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:17:53.775092+00:00
-- url     : https://prove2.me/submissions/afccbbcc-84c2-4122-a4cd-cd1e230f0490

import Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial
import Definitions.hex_21.hex_d8.Def_BurauFaithful_FoxCalculus
import Theorems.hex_91.hex_d0.Thm_BurauFaithful_burau_eq_fox_jacobian

open BurauFaithful BraidsLinksMCG LaurentPolynomial

namespace MoodyFoxAux

/-- Exponent sum of a word. -/
noncomputable def ex (n : ℕ) (w : FreeGroup (Fin n)) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ)) w)

lemma ex_one (n : ℕ) : ex n 1 = 0 := by simp [ex]
lemma ex_of (n : ℕ) (k : Fin n) : ex n (FreeGroup.of k) = 1 := by simp [ex]
lemma ex_mul (n : ℕ) (x y : FreeGroup (Fin n)) : ex n (x * y) = ex n x + ex n y := by
  simp [ex]
lemma ex_inv (n : ℕ) (x : FreeGroup (Fin n)) : ex n x⁻¹ = - ex n x := by simp [ex]

lemma foxHom_val (n : ℕ) (j : Fin n) (w : FreeGroup (Fin n)) :
    ((foxHom n j w : (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ˣ) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) = !![T (ex n w), foxAb n j w; 0, 1] := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    ext a b; fin_cases a <;> fin_cases b <;> simp [foxAb, ex]
  | of k =>
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [foxAb, ex, foxHom, foxGen, foxGenMatrix]
  | inv_of k _ =>
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [foxAb, ex, foxHom, foxGen, foxGenMatrixInv, Units.inv_mk]
  | mul x y hx hy =>
    have hxy : ((foxHom n j (x * y) : (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ˣ) :
        Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
        !![T (ex n x), foxAb n j x; 0, 1] * !![T (ex n y), foxAb n j y; 0, 1] := by
      rw [map_mul, Units.val_mul, hx, hy]
    have h01 : foxAb n j (x * y) = foxAb n j x + T (ex n x) * foxAb n j y := by
      have := congrFun (congrFun hxy 0) 1
      simp only [foxAb] at this ⊢
      rw [this]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hxy, h01, ex_mul, T_add, Matrix.mul_fin_two]
    simp only [mul_zero, add_zero, mul_one, zero_mul, zero_add]
    rw [add_comm (T (ex n x) * foxAb n j y)]

lemma foxAb_mul (n : ℕ) (j : Fin n) (x y : FreeGroup (Fin n)) :
    foxAb n j (x * y) = foxAb n j x + T (ex n x) * foxAb n j y := by
  have h := congrFun (congrFun (foxHom_val n j (x * y)) 0) 1
  rw [map_mul, Units.val_mul, foxHom_val, foxHom_val] at h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h
  rw [← h]; ring

lemma foxAb_one (n : ℕ) (j : Fin n) : foxAb n j 1 = 0 := by simp [foxAb]

lemma foxAb_of (n : ℕ) (j k : Fin n) :
    foxAb n j (FreeGroup.of k) = if k = j then 1 else 0 := by
  simp [foxAb, foxHom, foxGen, foxGenMatrix]

lemma foxAb_inv (n : ℕ) (j : Fin n) (x : FreeGroup (Fin n)) :
    foxAb n j x⁻¹ = -(T (- ex n x) * foxAb n j x) := by
  have h := foxAb_mul n j x⁻¹ x
  rw [inv_mul_cancel, foxAb_one, ex_inv] at h
  linear_combination -h

lemma foxAb_conj (n : ℕ) (j k : Fin n) (g : FreeGroup (Fin n)) :
    foxAb n j (g * FreeGroup.of k * g⁻¹) =
      (1 - T 1) * foxAb n j g + T (ex n g) * (if k = j then 1 else 0) := by
  rw [foxAb_mul, foxAb_mul, foxAb_inv, foxAb_of, ex_mul, ex_of, T_add]
  have h : (T (ex n g) : LaurentPolynomial ℤ) * T 1 * T (-ex n g) = T 1 := by
    rw [← T_add, ← T_add]; congr 1; ring
  linear_combination (-foxAb n j g) * h

end MoodyFoxAux

open MoodyFoxAux in
theorem solution (n : ℕ)
    (R : ArtinBraidGroup (n + 3) →* (Monoid.End (FreeGroup (Fin (n + 3))))ᵐᵒᵖ)
    (hR : ∀ i : Fin (n + 3 - 1), (R (sigma i)).unop = artinEndo (n + 3) i)
    (Φ : ArtinBraidGroup (n + 3)) (g : FreeGroup (Fin (n + 3)))
    (hg : (R Φ).unop (FreeGroup.of 2) = g * FreeGroup.of 2 * g⁻¹) :
    moodyPoly n Φ = (1 - T 1) * (T 1 * foxAb (n + 3) 0 g - foxAb (n + 3) 1 g) := by
  unfold moodyPoly
  rw [burau_eq_fox_jacobian (n + 3) R hR Φ 2 0, burau_eq_fox_jacobian (n + 3) R hR Φ 2 1, hg,
    foxAb_conj, foxAb_conj]
  have h2 : (2 : ℕ) % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  have h20 : ((2 : Fin (n + 3)) = 0) = False := by
    simp [Fin.ext_iff, h2]
  have h21 : ((2 : Fin (n + 3)) = 1) = False := by
    simp [Fin.ext_iff, h2, Nat.one_mod_eq_one.mpr (by omega : n + 3 ≠ 1)]
  simp only [h20, h21, if_false]
  ring
