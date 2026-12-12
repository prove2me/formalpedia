-- Prove2me | solution 1 for GaussianResultant.quadratic_power_difference
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T13:14:26.502295+00:00
-- url     : https://prove2.me/submissions/cd31d48a-68ee-4c27-9783-be6e9a856566

import Mathlib

open Polynomial

namespace GaussianResultant

private theorem pow_eq_neg_of_sq_eq_neg_one {R : Type*} [CommRing R] {z : R}
    (hz : z ^ 2 = -1) {n : ℕ} (hn : n % 4 = 3) : z ^ n = -z := by
  have hfour : z ^ 4 = 1 := by
    calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hz]; ring
  have hthree : z ^ 3 = -z := by rw [pow_succ, hz]; ring
  conv_lhs => rw [show n = 4 * (n / 4) + 3 by omega, pow_add, pow_mul, hfour, hthree,
    one_pow, one_mul]

/-- When the exponent is 3 modulo 4, the resultant of the Gaussian quadratic and the
power difference is 4 over every commutative ring. -/
private theorem quadratic_power_difference (R : Type*) [CommRing R] (n : ℕ)
    (hn : n % 4 = 3) :
    ((X : R[X]) ^ 2 + 1).resultant (X ^ n - X) = 4 := by
  nontriviality R
  have hn1 : 1 < n := by omega
  have hdeg : ((X : R[X]) ^ 2 + 1).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hdeg' : ((X : R[X]) ^ n - X).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hn1]
  change ((X : R[X]) ^ 2 + 1).resultant (X ^ n - X) _ _ = 4
  rw [hdeg, hdeg']
  let A := QuadraticAlgebra R (-1) 0
  let _ : Nontrivial A := (QuadraticAlgebra.algebraMap_injective (R := R) (a := -1) (b := 0)).nontrivial
  let i : A := ⟨0, 1⟩
  have hi : i ^ 2 = -1 := by
    rw [pow_two]
    apply QuadraticAlgebra.ext
    · change (0 * 0 + (-1) * 1 * 1 : R) = -1
      ring
    · change (0 * 1 + 1 * 0 + 0 * 1 * 1 : R) = -0
      ring
  have hi' : (-i) ^ 2 = -1 := by rw [neg_sq, hi]
  have hsplit : (X ^ 2 + 1 : A[X]) = (X - C i) * (X - C (-i)) := by
    rw [map_neg, sub_neg_eq_add, mul_comm (X - C i) (X + C i), ← sq_sub_sq]
    have hC : (C i : A[X]) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    rw [hC, sub_neg_eq_add]
  have hbound : ((X : A[X]) ^ n - X).natDegree ≤ n := by
    have hdegA : ((X : A[X]) ^ n - X).natDegree = n := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hn1]
    rw [hdegA]
  have hproduct :
      ((X ^ 2 + 1 : A[X])).resultant (X ^ n - X) 2 n =
        (X - C i).resultant (X ^ n - X) 1 n *
          (X - C (-i)).resultant (X ^ n - X) 1 n := by
    have h := resultant_mul_left (X - C i) (X - C (-i)) _ n hbound
    rw [← hsplit, natDegree_X_sub_C, natDegree_X_sub_C] at h
    exact h
  apply (QuadraticAlgebra.algebraMap_injective (R := R) (a := -1) (b := 0))
  rw [← resultant_map_map]
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, map_ofNat]
  rw [hproduct, resultant_X_sub_C_left _ _ _ hbound, resultant_X_sub_C_left _ _ _ hbound]
  simp only [eval_sub, eval_pow, eval_X, pow_eq_neg_of_sq_eq_neg_one hi hn,
    pow_eq_neg_of_sq_eq_neg_one hi' hn]
  calc
    (-i - i) * (-(-i) - -i) = -(4 : A) * i ^ 2 := by ring
    _ = 4 := by rw [hi]; ring

end GaussianResultant


theorem solution (R : Type*) [CommRing R] (n : ℕ)
    (hn : n % 4 = 3) :
    ((X : R[X]) ^ 2 + 1).resultant (X ^ n - X) = 4 :=
  GaussianResultant.quadratic_power_difference R n hn
