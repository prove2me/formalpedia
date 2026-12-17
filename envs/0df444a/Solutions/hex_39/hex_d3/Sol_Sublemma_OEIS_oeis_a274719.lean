-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a274719
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:17.809868+00:00
-- url     : https://prove2.me/submissions/399d1af3-bdc6-4f96-9321-7fa44b1e3cca

import Mathlib
import Definitions.hex_27.hex_1d.Def_Sublemma_Rem_oeis_a274719

set_option autoImplicit false

open Problem

open PowerSeries Problem

theorem a274719_pent (m N : ℕ) (h : m ≤ N) :
    coeff m (∏ k ∈ Finset.range N, (1 - X ^ (k + 1) : PowerSeries ℤ)) =
      coeff m (pentagonalSeries ℤ) := by
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  rw [← hs (Finset.range (N + (s.sup id).succ))
    ((Finset.subset_range_sup_succ s).trans (Finset.range_subset_range.mpr le_add_self))]
  induction (s.sup id).succ with
  | zero => rfl
  | succ j ih =>
    rw [ih, ← add_assoc, Finset.prod_range_succ, mul_sub, mul_one, map_sub,
      coeff_mul_X_pow', if_neg (by omega), sub_zero]

theorem a274719_b (M : ℕ) (hM : M ≠ 0) (h3 : ¬ 3 ∣ M) : b M = if IsSquare M then 1 else 0 := by
  unfold b
  rw [Finset.prod_congr rfl fun p hp => if_neg fun (h : p = 3) => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)]
  split_ifs with hs
  · obtain ⟨r, rfl⟩ := hs
    refine Finset.prod_eq_one fun p _ => ?_
    rw [Nat.factorization_mul (by aesop) (by aesop), Finsupp.add_apply, ← two_mul, pow_mul]
    norm_num
  · obtain ⟨p, hp, ho⟩ : ∃ p ∈ M.primeFactors, Odd (M.factorization p) := by
      by_contra! hc
      refine hs ⟨M.factorization.prod fun p e => p ^ (e / 2), ?_⟩
      rw [← Finsupp.prod_mul]
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM]
      refine Finsupp.prod_congr fun p hp => ?_
      rw [← pow_add]
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.1 (hc p hp)
      congr 1
      omega
    exact Finset.prod_eq_zero hp (by rw [ho.neg_one_pow]; norm_num)

theorem solution : ∀ n : ℕ, |a n| = A089806 n := by
  intro n
  show |coeff n (∏ k ∈ Finset.range n, (1 - X ^ (2 * (k + 1)) : PowerSeries ℤ))| = b _
  rw [show ∏ k ∈ Finset.range n, (1 - X ^ (2 * (k + 1)) : PowerSeries ℤ) = expand 2 two_ne_zero
    (∏ k ∈ Finset.range n, (1 - X ^ (k + 1))) by simp [map_prod, ← pow_mul], coeff_expand]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m two_pos, a274719_pent m _ (by omega),
      a274719_b _ (by omega) (by omega)]
    by_cases hm : ∃ k, pentagonal k = m
    · obtain ⟨k, rfl⟩ := hm
      rw [if_pos ⟨(6 * k - 1).natAbs, Nat.cast_injective (R := ℤ) (by
        rw [Int.natAbs_mul_self]; push_cast; linear_combination 12 * two_mul_natCast_pentagonal k)⟩,
        coeff_pentagonalSeries_pentagonal]
      rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]
    · rw [coeff_pentagonalSeries_eq_zero ℤ hm, if_neg, abs_zero]
      rintro ⟨r, hr⟩
      have h6 : ∀ s < 6, s * s % 6 = 1 → s = 1 ∨ s = 5 := by decide
      rcases h6 (r % 6) (r.mod_lt (by omega)) (by rw [← Nat.mul_mod]; omega) with h | h
      · obtain ⟨q, rfl⟩ : ∃ q, r = 6 * q + 1 := ⟨r / 6, by omega⟩
        refine hm ⟨-q, Nat.cast_injective (R := ℤ) ?_⟩
        have := two_mul_natCast_pentagonal_neg q
        linarith
      · obtain ⟨q, rfl⟩ : ∃ q, r = 6 * q + 5 := ⟨r / 6, by omega⟩
        refine hm ⟨q + 1, Nat.cast_injective (R := ℤ) ?_⟩
        have := two_mul_natCast_pentagonal (q + 1)
        linarith
  · rw [if_neg (by omega), a274719_b _ (by omega) (by omega), if_neg, abs_zero]
    rintro ⟨r, hr⟩
    have h8 : ∀ s < 8, s * s % 8 ≠ 5 := by decide
    exact h8 (r % 8) (r.mod_lt (by omega)) (by rw [← Nat.mul_mod, ← hr]; omega)
