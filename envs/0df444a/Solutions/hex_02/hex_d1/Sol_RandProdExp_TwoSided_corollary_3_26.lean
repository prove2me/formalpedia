-- Prove2me | solution 1 for RandProdExp.TwoSided.corollary_3_26
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:22:46.937375+00:00
-- url     : https://prove2.me/submissions/a81263ba-a391-4901-8d59-e7c8ff9017d5

import Mathlib

open Real Chebyshev

lemma rpe326_poly (s l : ℝ) (hs : 0 ≤ s) (hl : 2 / 5 ≤ l) (hl1 : l ≤ 1) :
    s ^ 4 / 4 - 200000 ≤ s ^ 4 * l - l - 4 * s - 8 * s ^ 3 := by
  have h1 : s ^ 4 * (2 / 5) ≤ s ^ 4 * l := by gcongr
  have h2 : 0 ≤ 3/20 * s ^ 4 - 8 * s ^ 3 - 4 * s + 199999 := by
    nlinarith [sq_nonneg (s ^ 2 - 40 * s), sq_nonneg (s - 40), sq_nonneg (s ^ 2 - 30 * s - 400),
      mul_nonneg hs (sq_nonneg (s - 40))]
  linarith

lemma rpe326_theta_lower (n : ℕ) : (n : ℝ) / 4 - 200000 ≤ θ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := √(√(n : ℝ)) with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = √(n : ℝ) := by rw [hsdef, sq_sqrt (sqrt_nonneg _)]
  have hs4 : s ^ 4 = (n : ℝ) := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, sq_sqrt (by positivity)]
  have hlogn : log n ≤ 4 * s := by
    rw [← hs4, log_pow]
    have := log_le_sub_one_of_pos hs0
    push_cast; linarith
  have hlogn0 : 0 ≤ log (n : ℝ) := log_nonneg hn1
  have hlog1 : log ((n : ℝ) + 1) ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have hl2 : 2 / 5 ≤ log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2' : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have key := theta_ge n
  have h3 : 2 * √(n : ℝ) * log n ≤ 8 * s ^ 3 := by
    rw [← hs2]
    have : 0 ≤ s ^ 2 := by positivity
    nlinarith
  have hp := rpe326_poly s (log 2) hs0.le hl2 hl2'
  rw [hs4] at hp
  linarith

theorem solution :
    ∃ C : ℝ, ∀ q : ℝ, 2 ≤ q → ∀ m : ℕ, 1 ≤ m →
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ m ∧ q < (p : ℝ) ∧ (p : ℝ) ≤ C * (q + Real.log (2 * (m : ℝ))) := by
  refine ⟨800017, fun q hq m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set L := log (2 * (m : ℝ)) with hL
  have hL0 : 0 ≤ L := log_nonneg (by linarith)
  have hlogm : log (m : ℝ) ≤ L := log_le_log (by linarith) (by linarith)
  set N : ℕ := ⌊12 * q + 4 * L + 800000⌋₊ + 1 with hN
  have hNgt : 12 * q + 4 * L + 800000 < N := by
    rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have hNle : (N : ℝ) ≤ 12 * q + 4 * L + 800001 := by
    rw [hN]; push_cast
    have := Nat.floor_le (show 0 ≤ 12 * q + 4 * L + 800000 by positivity)
    linarith
  have hthq : θ q ≤ 3 * q := by
    have := theta_le_log4_mul_x (show 0 ≤ q by linarith)
    have h4 : log 4 ≤ 3 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    nlinarith
  have hlow := rpe326_theta_lower N
  by_contra hcon
  push Not at hcon
  set S := (Nat.primesLE N).filter (fun p : ℕ => q < (p : ℝ)) with hS
  have hdvd : ∏ p ∈ S, p ∣ m := by
    apply Finset.prod_primes_dvd
    · intro p hp
      have := (Finset.mem_filter.1 hp).1
      exact (Nat.prime_iff.1 (Nat.prime_of_mem_primesLE this))
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      by_contra hnd
      have hpr := Nat.prime_of_mem_primesLE hp1
      have hpN : p ≤ N := Nat.le_of_mem_primesLE hp1
      have := hcon p hpr hnd hp2
      have : (p : ℝ) ≤ N := by exact_mod_cast hpN
      nlinarith
  have hSlog : ∑ p ∈ S, log (p : ℝ) ≤ log m := by
    rw [← log_prod]
    · apply log_le_log
      · apply Finset.prod_pos; intro p hp
        exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.1 hp).1).pos
      · rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega) hdvd
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.1 hp).1).ne_zero
  have hrest : ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => ¬ q < (p : ℝ)), log (p : ℝ) ≤ θ q := by
    rw [theta_eq_sum_primesLE q]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hpr := Nat.prime_of_mem_primesLE hp1
      push Not at hp2
      exact Nat.mem_primesLE.2 ⟨Nat.le_floor hp2, hpr⟩
    · intro p _ _; exact log_natCast_nonneg p
  have hsplit : θ N = ∑ p ∈ S, log (p : ℝ) +
      ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => ¬ q < (p : ℝ)), log (p : ℝ) := by
    rw [theta_eq_sum_primesLE_log, hS, Finset.sum_filter_add_sum_filter_not]
  linarith
