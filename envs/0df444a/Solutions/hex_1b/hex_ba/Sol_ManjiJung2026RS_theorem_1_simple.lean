-- Prove2me | solution 1 for ManjiJung2026RS.theorem_1_simple
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:51:18.646293+00:00
-- url     : https://prove2.me/submissions/bcc01668-5b90-445f-85e4-c49d3b9b958d

import Theorems.hex_90.hex_36.Thm_ManjiJung2026RS_P_zero
import Theorems.hex_19.hex_83.Thm_ManjiJung2026RS_P_one
import Theorems.hex_b3.hex_10.Thm_ManjiJung2026RS_P_rec
import Theorems.hex_b7.hex_f3.Thm_ManjiJung2026RS_P_ne_zero

open Polynomial ManjiJung2026RS

namespace WeightRoots

/-- A differential identity obtained by differentiating recurrence (1). -/
lemma differential (n : ℕ) :
    X * (X ^ 2 + 6 * X + 1) * derivative (P n) =
      ((n : ℝ[X]) * (3 * X + 1) + 2 * (X + 1)) * P n - ((n : ℝ[X]) * (X + 1) + 2) * P (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [P_zero, P_one, derivative_one]; push_cast; ring
  | one =>
    rw [P_rec 0, P_zero, P_one, derivative_add, derivative_one, derivative_X]
    push_cast
    ring
  | more n h₀ h₁ =>
    rw [P_rec (n + 1), P_rec n] at *
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_one,
      derivative_ofNat, derivative_X, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
    linear_combination (1 - X) * h₁ + 2 * X * h₀

lemma at_zero (n : ℕ) : (P n).eval 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P_zero]
  | one => simp [P_one]
  | more n _ h => simp [P_rec n, h]

lemma consecutive (n : ℕ) (y : ℝ) (hy : (P n).eval y = 0) : (P (n + 1)).eval y ≠ 0 := by
  have hn : y ≠ 0 := by rintro rfl; rw [at_zero] at hy; exact one_ne_zero hy
  induction n with
  | zero => simp [P_zero] at hy
  | succ n ih =>
    intro h
    rw [P_rec n] at h
    simp [hy, hn] at h
    exact ih h hy

/-- At a rational point with b y = -a, clearing denominators leaves b^n modulo a. -/
lemma scaled (a b : ℕ) {y : ℝ} (hy : (b : ℝ) * y = -(a : ℝ)) (n : ℕ) :
    ∃ z : ℤ, (b : ℝ) ^ n * (P n).eval y = (b : ℝ) ^ n + (a : ℝ) * z := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp [P_zero]⟩
  | one =>
    refine ⟨-1, ?_⟩
    simp only [P_one, eval_add, eval_X, eval_one, pow_one, Int.cast_neg, Int.cast_one]
    linarith
  | more n h₀ h₁ =>
    obtain ⟨u, hu⟩ := h₀
    obtain ⟨v, hv⟩ := h₁
    refine ⟨(b : ℤ) ^ (n + 1) + (b + (a : ℤ)) * v -
      2 * b * ((b : ℤ) ^ n + a * u), ?_⟩
    rw [P_rec n, eval_add, eval_mul, eval_mul, eval_sub, eval_one, eval_X, eval_mul, eval_X, eval_ofNat]
    push_cast
    simp only [pow_succ] at hu hv ⊢
    linear_combination
      ((b : ℝ) + a) * hv - 2 * a * b * hu +
      (b : ℝ) ^ n * b * (2 * (P n).eval y - (P (n + 1)).eval y) * hy

lemma numerator (a b : ℕ) (h : Nat.Coprime a b) {y : ℝ} (hy : (b : ℝ) * y = -(a : ℝ))
    (n : ℕ) (hr : (P n).eval y = 0) : a = 1 := by
  obtain ⟨z, hz⟩ := scaled a b hy n
  rw [hr, mul_zero] at hz
  have hd : (a : ℤ) ∣ (b : ℤ) ^ n := by
    refine ⟨-z, ?_⟩
    exact_mod_cast (show (b : ℝ) ^ n = (a : ℝ) * -(z : ℝ) by linarith)
  exact (h.pow_right n).eq_one_of_dvd (by exact_mod_cast hd)

lemma nonzero_derivative (n : ℕ) (y : ℝ) (hy : (P n).eval y = 0) :
    (derivative (P n)).eval y ≠ 0 := by
  intro hd
  have he := congrArg (Polynomial.eval y) (differential n)
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat,
    eval_natCast, hy, hd, mul_zero] at he
  have h : (n : ℝ) * (y + 1) + 2 = 0 :=
    (mul_eq_zero.mp (by simpa using he.symm :
      ((n : ℝ) * (y + 1) + 2) * (P (n + 1)).eval y = 0)).resolve_right (consecutive n y hy)
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ho
  · have hb : (k : ℝ) * y = -((k + 1 : ℕ) : ℝ) := by
      push_cast at h ⊢
      linarith
    have hc : Nat.Coprime (k + 1) k := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left k)
    have hk : k = 0 := by have := numerator _ _ hc hb _ hy; omega
    subst k
    norm_num at h
  · have hb : (n : ℝ) * y = -((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hc : Nat.Coprime (n + 2) n :=
      Nat.coprime_self_add_left.mpr (Nat.coprime_two_left.mpr ho)
    have := numerator _ _ hc hb _ hy
    omega

end WeightRoots

theorem solution (n : ℕ) (y : ℝ) (hy : (P n).IsRoot y) :
    (P n).rootMultiplicity y = 1 := by
  have hp := (Polynomial.rootMultiplicity_pos (P_ne_zero n)).mpr hy
  have hl : ¬1 < (P n).rootMultiplicity y := fun h =>
    WeightRoots.nonzero_derivative n y hy
      ((Polynomial.one_lt_rootMultiplicity_iff_isRoot (P_ne_zero n)).mp h).2
  omega
