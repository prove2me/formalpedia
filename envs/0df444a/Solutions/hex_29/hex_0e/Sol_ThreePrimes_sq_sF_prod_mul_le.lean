-- Prove2me | solution 1 for ThreePrimes.sq_sF_prod_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:28:34.291205+00:00
-- url     : https://prove2.me/submissions/33c7465e-85f8-4f38-8a5c-4c377d85c6f5

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries
import Theorems.hex_46.hex_c7.Thm_ThreePrimes_abs_sF_le

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem gDiv_apply (N d : ℕ) : gDiv N d = if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0 := rfl

theorem isMultiplicative_gDiv (N : ℕ) : (gDiv N).IsMultiplicative := by
  refine ⟨by simp [gDiv_apply], fun {m n} hmn ↦ ?_⟩
  simp only [gDiv_apply]
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  by_cases h : m * n ∣ N
  · rw [if_pos ⟨hmn0, h⟩, if_pos ⟨hm, dvd_trans (dvd_mul_right m n) h⟩,
      if_pos ⟨hn, dvd_trans (dvd_mul_left n m) h⟩]
    push_cast; ring
  · rw [if_neg (fun h' ↦ h h'.2)]
    by_cases hmN : m ∣ N
    · by_cases hnN : n ∣ N
      · exact absurd (hmn.mul_dvd_of_dvd_of_dvd hmN hnN) h
      · rw [if_neg (show ¬ (n ≠ 0 ∧ n ∣ N) from fun h' ↦ hnN h'.2)]; ring
    · rw [if_neg (show ¬ (m ≠ 0 ∧ m ∣ N) from fun h' ↦ hmN h'.2)]; ring

theorem invTot3_apply (n : ℕ) : invTot3 n = ((n.totient : ℝ) ^ 3)⁻¹ := rfl

theorem isMultiplicative_invTot3 : invTot3.IsMultiplicative := by
  refine ⟨by simp [invTot3_apply], fun {m n} hmn ↦ ?_⟩
  simp only [invTot3_apply, Nat.totient_mul hmn]
  push_cast
  rw [mul_pow, mul_inv]

theorem isMultiplicative_sF (N : ℕ) : (sF N).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul
    ((isMultiplicative_gDiv N).mul isMultiplicative_moebius.intCast)).pmul
    isMultiplicative_invTot3

theorem cube_le_bnd {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ 3 ≤ bnd p * ((p : ℝ) - 1) ^ 4 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · norm_num [bnd]
  by_cases h3 : p = 3
  · subst h3; norm_num [bnd]
  have h2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have h5 : 5 ≤ p := by
    have := hp.two_le
    omega
  simp only [bnd, h2, h3, if_false, one_mul]
  have h5' : (5 : ℝ) ≤ p := by exact_mod_cast h5
  nlinarith [sq_nonneg ((p : ℝ) - 1), sq_nonneg ((p : ℝ) - 5), mul_nonneg (sub_nonneg.2 h5')
    (sq_nonneg ((p : ℝ) - 1))]

theorem prod_bnd_le (t : Finset ℕ) : ∏ p ∈ t, bnd p ≤ 16 := by
  have h1 : ∀ p, 1 ≤ bnd p := by
    intro p; unfold bnd; split_ifs <;> norm_num
  calc ∏ p ∈ t, bnd p = ∏ p ∈ t ∩ {2, 3}, bnd p := by
        refine (prod_subset inter_subset_left fun p hp hnot ↦ ?_).symm
        simp only [mem_inter, mem_insert, mem_singleton, not_and, not_or] at hnot
        obtain ⟨h2, h3⟩ := hnot hp
        simp [bnd, h2, h3]
    _ ≤ ∏ p ∈ ({2, 3} : Finset ℕ), bnd p :=
        prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ ↦ (zero_le_one.trans (h1 p)))
          fun p _ _ ↦ h1 p
    _ = 16 := by norm_num [bnd]

end ThreePrimes
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (N : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    sF N (∏ p ∈ t, p) ^ 2 * ((∏ p ∈ t, p : ℕ) : ℝ) ^ 3 ≤ 16 := by
  rw [(isMultiplicative_sF N).map_prod_of_prime t ht]
  push_cast
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine le_trans (prod_le_prod (fun p _ ↦ by positivity) fun p hp ↦ ?_) (prod_bnd_le t)
  have hpp := ht p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have habs : |sF N p| ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
    have := abs_sF_le N p
    rwa [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one] at this
  have hsq : sF N p ^ 2 ≤ (1 / ((p : ℝ) - 1) ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hb := cube_le_bnd hpp
  calc sF N p ^ 2 * (p : ℝ) ^ 3 ≤ (1 / ((p : ℝ) - 1) ^ 2) ^ 2 * (bnd p * ((p : ℝ) - 1) ^ 4) :=
        mul_le_mul hsq hb (by positivity) (by positivity)
    _ = bnd p := by field_simp
