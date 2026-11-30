-- Prove2me | Definitions.hex_e4.hex_32.Def_Pochhammer_PochhammerTransform
-- name    : Pochhammer_PochhammerTransform
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:04:11.101337+00:00
-- url     : https://prove2.me/theorems/e43298af-75aa-4063-888a-00d5aa0c2413
-- title:
--   Pochhammer Transform
-- statement:
--   Definitions and structural lemmas for Pochhammer Transform, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.SMul
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
variable (R : Type*) [CommRing R]
@[simp] theorem coeff_ascPochhammer (n k : ℕ) :
    (ascPochhammer R n).coeff k = (n.stirlingFirst k : R) := by
  induction n generalizing k with
  | zero =>
      cases k <;> simp [Polynomial.coeff_one]
  | succ n ih =>
      cases k with
      | zero =>
          simp [ascPochhammer_succ_left]
      | succ k =>
          rw [ascPochhammer_succ_right]
          simp [mul_add, ih, Nat.stirlingFirst_succ_succ,
            mul_comm, add_comm]
noncomputable def inverseAscPochhammerBasis (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial k (((-1 : R) ^ (n - k)) * (n.stirlingSecond k : R))
def signedStirlingSecond (n k : ℕ) : R :=
  (-1 : R) ^ n * (-1 : R) ^ k * (n.stirlingSecond k : R)
theorem signedStirlingSecond_succ_succ (n k : ℕ) :
    signedStirlingSecond R (n + 1) (k + 1) =
      signedStirlingSecond R n k -
        signedStirlingSecond R n (k + 1) * ((k + 1 : ℕ) : R) := by
  simp [signedStirlingSecond, Nat.stirlingSecond_succ_succ,
    pow_succ, Nat.cast_add, Nat.cast_mul]; ring
@[simp] theorem signedStirlingSecond_succ_zero (n : ℕ) :
    signedStirlingSecond R (n + 1) 0 = 0 := by
  simp [signedStirlingSecond]
theorem ascPochhammer_mul_X (k : ℕ) :
    ascPochhammer R k * Polynomial.X =
      ascPochhammer R (k + 1) -
        (k : R) • ascPochhammer R k := by
  rw [ascPochhammer_succ_right]
  simp [mul_add, Polynomial.smul_eq_C_mul, mul_comm]
theorem sum_signedStirlingSecond_mul_ascPochhammer (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        signedStirlingSecond R n k • ascPochhammer R k =
      Polynomial.X ^ n := by
  induction n with
  | zero =>
      simp [signedStirlingSecond]
  | succ n ih =>
      have hshift :
          ∑ k ∈ Finset.range (n + 1),
              (signedStirlingSecond R n k * (k : R)) •
                ascPochhammer R k
            =
          ∑ k ∈ Finset.range (n + 1),
              (signedStirlingSecond R n (k + 1) *
                ((k + 1 : ℕ) : R)) •
                ascPochhammer R (k + 1) := by
        rw [
          Finset.sum_range_succ'
            (fun k =>
              (signedStirlingSecond R n k * (k : R)) •
                ascPochhammer R k) n,
          Finset.sum_range_succ
            (fun k =>
              (signedStirlingSecond R n (k + 1) *
                ((k + 1 : ℕ) : R)) •
                ascPochhammer R (k + 1)) n
        ]
        simp [signedStirlingSecond,
          Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]

      rw [
        Finset.sum_range_succ'
          (fun k =>
            signedStirlingSecond R (n + 1) k •
              ascPochhammer R k) (n + 1)
      ]
      simp only [signedStirlingSecond_succ_zero, zero_smul]
      simp_rw [signedStirlingSecond_succ_succ]
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib]
      rw [← hshift]
      rw [pow_succ, ← ih, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      simp only [add_zero]
      simp_rw [smul_mul_assoc]
      simp_rw [ascPochhammer_mul_X]
      simp_rw [smul_sub]
      simp_rw [smul_smul]
theorem neg_one_pow_sub_mul_stirlingSecond
    {n k : ℕ} (hk : k ≤ n) :
    ((-1 : R) ^ (n - k)) * (n.stirlingSecond k : R) =
      signedStirlingSecond R n k := by
  unfold signedStirlingSecond
  have hpow :
      (-1 : R) ^ n =
        (-1 : R) ^ (n - k) * (-1 : R) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hpow]
  have hs :
      (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← mul_pow]
    simp
  calc
    (-1 : R) ^ (n - k) * (n.stirlingSecond k : R)
        =
      (-1 : R) ^ (n - k) * 1 *
        (n.stirlingSecond k : R) := by simp
    _ =
      (-1 : R) ^ (n - k) *
        (((-1 : R) ^ k) * ((-1 : R) ^ k)) *
          (n.stirlingSecond k : R) := by rw [hs]
    _ =
      ((-1 : R) ^ (n - k) * (-1 : R) ^ k) *
        (-1 : R) ^ k * (n.stirlingSecond k : R) := by
      simp only [mul_assoc]
theorem sum_stirlingSecond_mul_ascPochhammer (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (((-1 : R) ^ (n - k)) * (n.stirlingSecond k : R)) •
        ascPochhammer R k
      = Polynomial.X ^ n := by
  calc
    ∑ k ∈ Finset.range (n + 1),
        (((-1 : R) ^ (n - k)) *
          (n.stirlingSecond k : R)) • ascPochhammer R k
        =
      ∑ k ∈ Finset.range (n + 1),
        signedStirlingSecond R n k • ascPochhammer R k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [neg_one_pow_sub_mul_stirlingSecond
            (R := R)
            (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    _ = Polynomial.X ^ n :=
      sum_signedStirlingSecond_mul_ascPochhammer (R := R) n
noncomputable def ascPochhammerTransform :
    Polynomial R →ₗ[R] Polynomial R :=
  Polynomial.lsum fun n => LinearMap.id.smulRight (ascPochhammer R n)
@[simp] theorem ascPochhammerTransform_monomial (n : ℕ) (a : R) :
    ascPochhammerTransform R (Polynomial.monomial n a) = a • ascPochhammer R n := by
  simp [ascPochhammerTransform]
@[simp] theorem ascPochhammerTransform_X_pow (n : ℕ) :
    ascPochhammerTransform R (Polynomial.X ^ n) = ascPochhammer R n := by
  rw [Polynomial.X_pow_eq_monomial]
  simp
noncomputable def ascPochhammerInverseTransform :
    Polynomial R →ₗ[R] Polynomial R :=
  Polynomial.lsum fun n =>
    LinearMap.id.smulRight (inverseAscPochhammerBasis R n)
@[simp] theorem ascPochhammerInverseTransform_monomial
    (n : ℕ) (a : R) :
    ascPochhammerInverseTransform R (Polynomial.monomial n a) =
      a • inverseAscPochhammerBasis R n := by
  simp [ascPochhammerInverseTransform]
@[simp] theorem ascPochhammerInverseTransform_X_pow (n : ℕ) :
    ascPochhammerInverseTransform R (Polynomial.X ^ n) =
      inverseAscPochhammerBasis R n := by
  rw [Polynomial.X_pow_eq_monomial]
  simp
theorem ascPochhammerTransform_inverseAscPochhammerBasis (n : ℕ) :
    ascPochhammerTransform R (inverseAscPochhammerBasis R n) =
      Polynomial.X ^ n := by
  simp [inverseAscPochhammerBasis, sum_stirlingSecond_mul_ascPochhammer]
theorem ascPochhammerTransform_inverseTransform (p : Polynomial R) :
    ascPochhammerTransform R
      (ascPochhammerInverseTransform R p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | monomial n a =>
      rw [ascPochhammerInverseTransform_monomial]
      rw [map_smul]
      rw [ascPochhammerTransform_inverseAscPochhammerBasis]
      exact Polynomial.smul_X_eq_monomial
theorem ascPochhammerTransform_apply (p : Polynomial R) :
    ascPochhammerTransform R p = p.sum fun n a ↦ a • ascPochhammer R n := by
  simp [ascPochhammerTransform]
theorem coeff_ascPochhammerTransform (p : Polynomial R) (k : ℕ) :
    (ascPochhammerTransform R p).coeff k =
      p.sum (fun n a ↦ a * (n.stirlingFirst k : R)) := by
  rw [ascPochhammerTransform_apply]
  simp [coeff_ascPochhammer]
theorem coeff_ascPochhammerTransform_eq_sum_range
    (p : Polynomial R) (k : ℕ) :
    (ascPochhammerTransform R p).coeff k =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        p.coeff n * (n.stirlingFirst k : R) := by
  rw [coeff_ascPochhammerTransform]
  simpa using
    (Polynomial.sum_over_range p
      (f := fun n a ↦ a * (n.stirlingFirst k : R))
      (fun n => by simp))
theorem coeff_natDegree_ascPochhammerTransform (p : Polynomial R) :
    (ascPochhammerTransform R p).coeff p.natDegree =
      p.coeff p.natDegree := by
  rw [coeff_ascPochhammerTransform_eq_sum_range]
  rw [Finset.sum_eq_single_of_mem p.natDegree (by simp)]
  · simp [Nat.stirlingFirst_self]
  · intro n hn hne
    have hle : n ≤ p.natDegree :=
      Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hlt : n < p.natDegree :=
      Nat.lt_of_le_of_ne hle hne
    simp [Nat.stirlingFirst_eq_zero_of_lt hlt]
theorem ascPochhammerTransform_injective :
    Function.Injective (ascPochhammerTransform R) := by
  intro p q hpq
  by_contra hne
  letI : Nontrivial R :=
    Polynomial.Nontrivial.of_polynomial_ne hne
  have hpq0 : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hmap :
      ascPochhammerTransform R (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  have hc :
      ((ascPochhammerTransform R) (p - q)).coeff
          (p - q).natDegree = 0 := by
    rw [hmap]
    simp
  rw [coeff_natDegree_ascPochhammerTransform R (p - q)] at hc
  have hmem :
      (p - q).natDegree ∈ (p - q).support :=
    Polynomial.natDegree_mem_support_of_nonzero hpq0
  have hcoeff :
      (p - q).coeff (p - q).natDegree ≠ 0 := by
    exact Polynomial.mem_support_iff.mp hmem
  exact hcoeff hc
noncomputable def ascPochhammerLinearEquiv :
    Polynomial R ≃ₗ[R] Polynomial R where
  toLinearMap := ascPochhammerTransform R
  invFun := ascPochhammerInverseTransform R
  left_inv p := by
    apply ascPochhammerTransform_injective (R := R)
    exact ascPochhammerTransform_inverseTransform
      (R := R) (ascPochhammerTransform R p)
  right_inv p := by
    exact ascPochhammerTransform_inverseTransform (R := R) p
end


