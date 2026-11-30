-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Spectral.logSum_double
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:35:35.153163+00:00
-- url     : https://prove2.me/submissions/f2df3a7e-03a4-4580-81e5-c1820e4f9fc6

import Definitions.hex_1f.hex_f1.Def_CKKSPrecision_FourierUnits_logSum

set_option autoImplicit false

namespace CKKSAux_half

open Complex

lemma five_pow_two_pow (e : ℕ) : ∃ c : ℕ, Odd c ∧ 5 ^ (2 ^ e) = 1 + 2 ^ (e + 2) * c := by
  induction e with
  | zero => exact ⟨1, odd_one, by norm_num⟩
  | succ e ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c + 2 ^ (e + 1) * c ^ 2, ?_, ?_⟩
    · have : Even (2 ^ (e + 1) * c ^ 2) :=
        (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right _
      exact hc.add_even this
    · rw [show 2 ^ (e + 1) = 2 ^ e * 2 from pow_succ 2 e, pow_mul, h]; ring

lemma sum_split (f : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 ^ (n + 1)), f j = ∑ j ∈ Finset.range (2 ^ n), (f j + f (2 ^ n + j)) := by
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_add_distrib]

lemma exp_factor_eq (q k j : ℕ) :
    Complex.exp (((-2 * Real.pi * (j : ℝ) * ((2 * k : ℕ) : ℝ) / ((2 ^ (q + 1 + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.I) =
    Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.I) := by
  congr 3
  push_cast
  field_simp
  ring

lemma exp_factor_eq' (q k j : ℕ) :
    Complex.exp (((-2 * Real.pi * ((2 ^ (q + 1) + j : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) /
      ((2 ^ (q + 1 + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.I) := by
  have harg : (-2 * Real.pi * ((2 ^ (q + 1) + j : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) /
      ((2 ^ (q + 1 + 1) : ℕ) : ℝ) : ℝ) =
      (-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ)) + (-(k : ℝ)) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [harg]
  have : (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ)) + (-(k : ℝ)) * (2 * Real.pi) : ℝ) : ℂ)
      * Complex.I = ((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
        + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma log_pair (q j : ℕ) :
    Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((2 ^ (q + 1 + 3) : ℕ) : ℂ)) ^ (5 ^ j)‖ +
      Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((2 ^ (q + 1 + 3) : ℕ) : ℂ)) ^
        (5 ^ (2 ^ (q + 1) + j))‖ =
    Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((2 ^ (q + 3) : ℕ) : ℂ)) ^ (5 ^ j)‖ := by
  set W := Complex.exp (2 * Real.pi * Complex.I / ((2 ^ (q + 1 + 3) : ℕ) : ℂ)) with hWdef
  set V := Complex.exp (2 * Real.pi * Complex.I / ((2 ^ (q + 3) : ℕ) : ℂ)) with hVdef
  have hW2 : W ^ 2 = V := by
    rw [hWdef, hVdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have hWm : W ^ (2 ^ (q + 3)) = -1 := by
    rw [hWdef, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨c, hc, h5⟩ := five_pow_two_pow (q + 1)
  have hodd : Odd (c * 5 ^ j) := hc.mul (Odd.pow (by decide))
  have hneg : W ^ (5 ^ (2 ^ (q + 1) + j)) = -(W ^ (5 ^ j)) := by
    rw [pow_add, h5, show (1 + 2 ^ (q + 1 + 2) * c) * 5 ^ j = 5 ^ j + 2 ^ (q + 3) * (c * 5 ^ j) by ring,
      pow_add, pow_mul, hWm, hodd.neg_one_pow]
    ring
  rw [hneg]
  set x := W ^ (5 ^ j) with hx
  have hx2 : x ^ 2 = V ^ (5 ^ j) := by rw [hx, ← pow_mul, mul_comm, pow_mul, hW2]
  have hV : IsPrimitiveRoot V (2 ^ (q + 3)) := by
    rw [hVdef]; exact Complex.isPrimitiveRoot_exp _ (by positivity)
  have hne : 1 - V ^ (5 ^ j) ≠ 0 := by
    intro h
    have h1 : V ^ (5 ^ j) = 1 := by linear_combination -h
    rw [hV.pow_eq_one_iff_dvd] at h1
    have : (2 : ℕ) ∣ 5 ^ j := (dvd_pow_self 2 (by omega : q + 3 ≠ 0)).trans h1
    have h2 : ¬ (2 : ℕ) ∣ 5 ^ j := by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact Odd.pow (by decide)
    exact h2 this
  have hprod : (1 - x) * (1 - -x) = 1 - V ^ (5 ^ j) := by rw [← hx2]; ring
  have h1 : (1 - x) ≠ 0 := by
    intro h; apply hne; rw [← hprod, h, zero_mul]
  have h2 : (1 - -x) ≠ 0 := by
    intro h; apply hne; rw [← hprod, h, mul_zero]
  rw [← Real.log_mul (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2), ← norm_mul, hprod]

end CKKSAux_half

open CKKSPrecision.FourierUnits.Spectral in
theorem solution (q k : ℕ) : logSum (q + 1) (2 * k) = logSum q k := by
  unfold logSum
  rw [CKKSAux_half.sum_split]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CKKSAux_half.exp_factor_eq, CKKSAux_half.exp_factor_eq', ← mul_add, ← Complex.ofReal_add,
    CKKSAux_half.log_pair]
