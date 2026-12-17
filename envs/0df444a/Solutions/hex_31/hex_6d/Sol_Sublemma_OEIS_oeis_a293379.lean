-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a293379
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:30.95443+00:00
-- url     : https://prove2.me/submissions/1187e3b0-4d17-4506-9be3-45f2bdc1d305

import Mathlib
import Definitions.hex_ce.hex_80.Def_Sublemma_Rem_oeis_a293379

set_option autoImplicit false

open Problem

/-! At each cutoff, Picard iteration gives a polynomial in exp(X) with integral
coefficients. Its exponential moments are realized by a product of integral
series, whose coefficients agree with the target by logarithmic differentiation. -/

namespace OMA.A293379
open PowerSeries Problem
open scoped PowerSeries

noncomputable def evalExp (p : Polynomial ℤ) : ℚ⟦X⟧ :=
  p.eval₂ (C.comp (Int.castRingHom ℚ)) (exp ℚ)

lemma approx {F : ℚ⟦X⟧} (hf : IsEgfA052886 F) (N : ℕ) :
    ∃ p, X ^ (N + 1) ∣ F - evalExp p := by
  induction N with
  | zero => exact ⟨0, by simpa [evalExp, X_dvd_iff] using hf.1⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.X - 1 + p ^ 2, ?_⟩
    have h := X_pow_dvd_iff.mp hp 0 (Nat.zero_lt_succ n)
    have h0 : constantCoeff (evalExp p) = 0 := by
      simpa [coeff_zero_eq_constantCoeff, hf.1] using h
    have d : X ∣ F + evalExp p := X_dvd_iff.mpr (by simp [hf.1, h0])
    simp only [evalExp, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_pow, ← hf.2]
    rw [pow_succ]
    convert mul_dvd_mul hp d using 1
    unfold evalExp
    ring

lemma moments {F : ℚ⟦X⟧} (hf : IsEgfA052886 F) (N : ℕ) :
    ∃ (S : Finset ℕ) (b : ℕ → ℤ), ∀ n ≤ N, (n.factorial : ℚ) * coeff n F =
      ∑ j ∈ S, (b j : ℚ) * (j : ℚ) ^ n := by
  obtain ⟨p, hp⟩ := approx hf N
  refine ⟨p.support, p.coeff, ?_⟩
  intro n hn
  have cn := X_pow_dvd_iff.mp hp n (Nat.lt_succ_of_le hn)
  rw [map_sub, sub_eq_zero] at cn
  rw [cn, evalExp, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [RingHom.comp_apply, Int.coe_castRingHom, coeff_C_mul, exp_pow_eq_rescale_exp,
    coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply]
  field_simp

def Realizes (G : ℤ⟦X⟧) := ∃ U : ℤ⟦X⟧, constantCoeff U = 1 ∧ X * derivative ℤ U = U * G

lemma unit : Realizes 0 := ⟨1, by simp, by simp⟩

lemma add {G H} (g : Realizes G) (h : Realizes H) : Realizes (G + H) := by
  obtain ⟨U, u, du⟩ := g
  obtain ⟨V, v, dv⟩ := h
  refine ⟨U * V, by simp [u, v], ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination V * du + U * dv

lemma scale {G} (g : Realizes G) (n : ℕ) : Realizes (C (n : ℤ) * G) := by
  induction n with
  | zero => simpa using unit
  | succ n ih => simpa [Nat.cast_succ, add_mul] using add ih g

noncomputable def geom (j : ℕ) : ℤ⟦X⟧ := mk (fun n => (j : ℤ) ^ n)

lemma signedGeom (j : ℕ) (b : ℤ) : Realizes (C b * (geom j - 1)) := by
  let T : ℤ⟦X⟧ := 1 - C (j : ℤ) * X
  have inv : geom j * T = 1 := by
    ext n
    cases n with
    | zero => simp [geom, T]
    | succ n =>
      simp only [T, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C]
      simp [geom, pow_succ, coeff_one]
  have dt : derivative ℤ T = -C (j : ℤ) := by simp [T, Derivation.leibniz]
  have base : geom j - 1 = geom j * C (j : ℤ) * X := by
    dsimp [T] at inv
    linear_combination inv
  have der := congrArg (derivative ℤ) inv
  simp only [Derivation.leibniz, smul_eq_mul, derivative_one, dt] at der
  cases b with
  | ofNat n =>
    apply scale _ n
    refine ⟨geom j, by simp [geom], ?_⟩
    rw [base]
    linear_combination X * geom j * der - X * derivative ℤ (geom j) * inv
  | negSucc n =>
    have neg : Realizes (-(geom j - 1)) := by
      refine ⟨T, by simp [T], ?_⟩
      rw [dt, base]
      linear_combination C (j : ℤ) * X * inv
    convert scale neg (n + 1) using 1
    change C (-((n + 1 : ℕ) : ℤ)) * _ = _
    rw [map_neg, neg_mul, mul_neg]

lemma product (S : Finset ℕ) (b : ℕ → ℤ) : Realizes (∑ j ∈ S, C (b j) * (geom j - 1)) := by
  induction S using Finset.induction_on with
  | empty => simpa using unit
  | insert j S hj ih => simpa [Finset.sum_insert hj] using add (signedGeom j (b j)) ih

end OMA.A293379

open OMA.A293379 PowerSeries in
theorem solution : ∀ F A : PowerSeries ℚ, IsEgfA052886 F → IsGf F A →
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n A = z := by
  intro F A hf ha N
  obtain ⟨S, b, hm⟩ := moments hf N
  let G := ∑ j ∈ S, C (b j) * (geom j - 1)
  obtain ⟨U, hu, hd⟩ : Realizes G := product S b
  have matchG (n : ℕ) (hn : n ≤ N) : (n.factorial : ℚ) * coeff n F = (coeff n G : ℤ) := by
    cases n with
    | zero => simp [G, geom, coeff_zero_eq_constantCoeff, hf.1]
    | succ n =>
      simp only [G, map_sum, coeff_C_mul, map_sub, geom, coeff_mk, coeff_one,
        Nat.succ_ne_zero, if_false, sub_zero, hm _ hn]
      push_cast
      rfl
  refine ⟨coeff N U, ?_⟩
  suffices ∀ n ≤ N, coeff n A = (coeff n U : ℤ) from this N le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, ha.1, hu]
    | succ n =>
      have ea := congrArg (coeff (n + 1)) ha.2
      have eb := congrArg (coeff (n + 1)) hd
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mul] at ea eb
      apply mul_right_cancel₀ (show (n : ℚ) + 1 ≠ 0 by positivity)
      rw [ea, ← Int.cast_natCast (R := ℚ) n, ← Int.cast_one (R := ℚ), ← Int.cast_add,
        ← Int.cast_mul, eb, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_mk, Int.cast_mul, ← matchG p.2 (by omega)]
      by_cases hz : p.2 = 0
      · simp [hz, coeff_zero_eq_constantCoeff, hf.1]
      · rw [ih p.1 (by omega) (by omega)]
