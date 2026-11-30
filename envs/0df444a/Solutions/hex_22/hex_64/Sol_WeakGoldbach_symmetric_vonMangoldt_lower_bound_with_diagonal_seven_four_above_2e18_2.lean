-- Prove2me | solution 2 for WeakGoldbach.symmetric_vonMangoldt_lower_bound_with_diagonal_seven_four_above_2e18
-- status  : ACCEPTED   (disprove)
-- author  : @OvermanOu
-- created : 2026-11-29T17:01:21.979861+00:00
-- url     : https://prove2.me/submissions/1e6d3609-df1a-478a-853d-ce96b11760fc

import Mathlib


open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace WeakGoldbach74MarginDisproof

/-! ### 1. Explicit logarithm bounds -/

lemma log_two_lt : Real.log 2 < (6932 / 10000 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6932 / 10000) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma log_three_lt : Real.log 3 < (10987 / 10000 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10987 / 10000) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma log_five_lt : Real.log 5 < (16095 / 10000 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16095 / 10000) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma log_ten_lt : Real.log 10 < (24 / 10 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 10) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma cheb30_const_lt :
    (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 <
      (9214 / 10000 : ℝ) := by
  linarith [log_two_lt, log_three_lt, log_five_lt]

/-! ### 2. Chebyshev's `T(n)` and 30-identity -/

noncomputable def Tsum (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ)

lemma Tsum_zero : Tsum 0 = 0 := by simp [Tsum]

lemma Tsum_one : Tsum 1 = 0 := by simp [Tsum]

lemma Tsum_succ (n : ℕ) : Tsum (n + 1) = Tsum n + Real.log ((n + 1 : ℕ) : ℝ) := by
  unfold Tsum
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp [Finset.mem_Icc])]
  ring

lemma Tsum_eq_sum_vonMangoldt (n : ℕ) :
    Tsum n = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * ((n / d : ℕ) : ℝ) := by
  unfold Tsum
  have hv : ∀ m ∈ Finset.Icc 1 n,
      Real.log (m : ℝ) = ∑ d ∈ Finset.Icc 1 n, if d ∣ m then (Λ d : ℝ) else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [← ArithmeticFunction.vonMangoldt_sum]
    symm
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, ne_eq]
      constructor
      · rintro ⟨⟨_, _⟩, hdm⟩
        exact ⟨hdm, by omega⟩
      · rintro ⟨hdm, hm0⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
        have hd_le : d ≤ n := (Nat.le_of_dvd (by omega) hdm).trans hm.2
        exact ⟨⟨hd_pos, hd_le⟩, hdm⟩
    · intro d _; rfl
  rw [Finset.sum_congr rfl hv, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
    have hset : (Finset.Icc 1 n).filter (fun m => d ∣ m) =
        (Finset.Icc 1 (n / d)).image (fun k => d * k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hd.1).2 (by simpa [mul_comm] using hmn)
      · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
        have hdm : d * k ≤ n := by
          calc
            d * k ≤ d * (n / d) := Nat.mul_le_mul_left d hkd
            _ ≤ n := Nat.mul_div_le n d
        exact ⟨⟨Nat.mul_pos hd.1 hk1, hdm⟩, ⟨k, rfl⟩⟩
    rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))]
    simp
  rw [hcard, mul_comm]

def w30Z (q : ℕ) : ℤ :=
  (q : ℤ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)

private lemma w30Z_mod (r : ℕ) (hr : r < 30) :
    0 ≤ w30Z r ∧ (1 ≤ r → r ≤ 5 → w30Z r = 1) := by
  interval_cases r <;> decide

lemma w30Z_periodic (k r : ℕ) (_hr : r < 30) :
    w30Z (30 * k + r) = w30Z r := by
  unfold w30Z
  have h2 : (30 * k + r) / 2 = 15 * k + r / 2 := by
    rw [show 30 * k + r = r + 2 * (15 * k) by omega, Nat.add_mul_div_left _ _ (by omega)]
    omega
  have h3 : (30 * k + r) / 3 = 10 * k + r / 3 := by
    rw [show 30 * k + r = r + 3 * (10 * k) by omega, Nat.add_mul_div_left _ _ (by omega)]
    omega
  have h5 : (30 * k + r) / 5 = 6 * k + r / 5 := by
    rw [show 30 * k + r = r + 5 * (6 * k) by omega, Nat.add_mul_div_left _ _ (by omega)]
    omega
  have h30 : (30 * k + r) / 30 = k + r / 30 := by
    rw [show 30 * k + r = r + 30 * k by omega, Nat.add_mul_div_left _ _ (by omega)]
    omega
  omega

lemma w30Z_nonneg (q : ℕ) : 0 ≤ w30Z q := by
  have hq : q = 30 * (q / 30) + q % 30 := (Nat.div_add_mod q 30).symm
  have hr : q % 30 < 30 := Nat.mod_lt q (by omega)
  rw [hq, w30Z_periodic _ _ hr]
  exact (w30Z_mod _ hr).1

lemma w30Z_small (q : ℕ) (hq1 : 1 ≤ q) (hq5 : q ≤ 5) : w30Z q = 1 :=
  (w30Z_mod q (by omega)).2 hq1 hq5

lemma psi_eq_sum_Icc_one (n : ℕ) :
    Chebyshev.psi (n : ℝ) = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  rw [show Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp [Finset.mem_Icc])]
  simp

lemma psi_sub_psi_div6_le (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤
      Tsum n - Tsum (n / 2) - Tsum (n / 3) - Tsum (n / 5) + Tsum (n / 30) := by
  rw [psi_eq_sum_Icc_one n, psi_eq_sum_Icc_one (n / 6)]
  have hsub : (∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ)) - ∑ d ∈ Finset.Icc 1 (n / 6), (Λ d : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, if n / 6 < d then (Λ d : ℝ) else 0 := by
    have hsplit : ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) =
        (∑ d ∈ Finset.Icc 1 n, if d ≤ n / 6 then (Λ d : ℝ) else 0) +
        (∑ d ∈ Finset.Icc 1 n, if n / 6 < d then (Λ d : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ≤ n / 6 <;> simp [hd, not_lt.mpr]
    have hlow : (∑ d ∈ Finset.Icc 1 n, if d ≤ n / 6 then (Λ d : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 (n / 6), (Λ d : ℝ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext d
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hle : n / 6 ≤ n := Nat.div_le_self n 6
        omega
      · intro d _; rfl
    linarith
  rw [hsub, Tsum_eq_sum_vonMangoldt n]
  have hTdiv : ∀ k : ℕ, 1 ≤ k →
      Tsum (n / k) = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * (((n / k) / d : ℕ) : ℝ) := by
    intro k hk
    rw [Tsum_eq_sum_vonMangoldt (n / k)]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self n k))]
    intro d hd hdnot
    simp only [Finset.mem_Icc, not_and, not_le] at hd hdnot
    have hzero : (n / k) / d = 0 := Nat.div_eq_of_lt (hdnot hd.1)
    simp [hzero]
  rw [hTdiv 2 (by omega), hTdiv 3 (by omega), hTdiv 5 (by omega), hTdiv 30 (by omega)]
  have hrhs : (∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * ((n / d : ℕ) : ℝ)) -
      (∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * (((n / 2) / d : ℕ) : ℝ)) -
      (∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * (((n / 3) / d : ℕ) : ℝ)) -
      (∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * (((n / 5) / d : ℕ) : ℝ)) +
      (∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * (((n / 30) / d : ℕ) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * (w30Z (n / d) : ℝ) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have hd2 : (n / 2) / d = (n / d) / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm 2 d, ← Nat.div_div_eq_div_mul]
    have hd3 : (n / 3) / d = (n / d) / 3 := by rw [Nat.div_div_eq_div_mul, mul_comm 3 d, ← Nat.div_div_eq_div_mul]
    have hd5 : (n / 5) / d = (n / d) / 5 := by rw [Nat.div_div_eq_div_mul, mul_comm 5 d, ← Nat.div_div_eq_div_mul]
    have hd30 : (n / 30) / d = (n / d) / 30 := by rw [Nat.div_div_eq_div_mul, mul_comm 30 d, ← Nat.div_div_eq_div_mul]
    rw [hd2, hd3, hd5, hd30]
    unfold w30Z
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hrhs]
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_Icc] at hd
  have hΛ : 0 ≤ (Λ d : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hgt : n / 6 < d
  · rw [if_pos hgt]
    have hq1 : 1 ≤ n / d := Nat.div_pos hd.2 hd.1
    have hq5 : n / d ≤ 5 := by
      have hmul : n < 6 * d := by
        by_contra hle
        push Not at hle
        have : 6 ≤ n / d := (Nat.le_div_iff_mul_le hd.1).2 (by linarith)
        have : d ≤ n / 6 := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
        omega
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd.1).2 (by omega))
    rw [w30Z_small _ hq1 hq5]
    simp
  · rw [if_neg hgt]
    have hw : (0 : ℝ) ≤ (w30Z (n / d) : ℝ) := by exact_mod_cast w30Z_nonneg (n / d)
    exact mul_nonneg hΛ hw

/-! ### 3. Elementary Stirling bounds for `Tsum` -/

lemma log_succ_div_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) hn_pos)
  have hm := mul_le_mul_of_nonneg_left h hn_pos.le
  have hsimp : (n : ℝ) * ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) = 1 := by
    push_cast; field_simp; ring
  linarith

lemma one_le_succ_mul_log_succ_div (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have harg : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos harg
  have hm := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
  have hsimp : ((n + 1 : ℕ) : ℝ) * (1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹) = 1 := by
    push_cast; field_simp; ring
  linarith

lemma Tsum_lower (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Tsum n := by
  induction n with
  | zero => simp [Tsum_zero]
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Tsum_one]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      rw [Tsum_succ]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
        Real.log_div hn1_pos.ne' hn_pos.ne'
      have hstep := log_succ_div_le n hn
      rw [hlog] at hstep
      have hid : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) =
          ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) + Real.log ((n + 1 : ℕ) : ℝ) +
            ((n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) - 1) := by
        push_cast; ring
      linarith

lemma Tsum_upper (n : ℕ) (hn : 1 ≤ n) :
    Tsum n ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [Tsum_one]
  | succ k hk ih =>
    rw [Tsum_succ]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
      Real.log_div hk1_pos.ne' hk_pos.ne'
    have hstep := one_le_succ_mul_log_succ_div k hk
    rw [hlog] at hstep
    have hid : (((k + 1 : ℕ) : ℝ) + 1) * Real.log ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 =
        (((k : ℝ) + 1) * Real.log (k : ℝ) - (k : ℝ) + 1) + Real.log ((k + 1 : ℕ) : ℝ) +
          (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) - 1) := by
      push_cast; ring
    linarith

lemma log_mul_sub_diff_le (x a : ℝ) (ha : 1 ≤ a) (hax : a ≤ x) :
    (x * Real.log x - x) - (a * Real.log a - a) ≤ (x - a) * Real.log x := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx_pos ha_pos)
  rw [Real.log_div hx_pos.ne' ha_pos.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h ha_pos.le
  have hsimp : a * (x / a - 1) = x - a := by field_simp
  linarith

lemma x_log_sub_mono {a x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    a * Real.log a - a ≤ x * Real.log x - x := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx_pos ha_pos)
  rw [Real.log_div hx_pos.ne' ha_pos.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hx_pos.le
  have hsimp : x * (1 - (x / a)⁻¹) = x - a := by field_simp
  have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg ha
  have hax_log : (a - x) * Real.log a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog_nn
  linarith

lemma neg_Tsum_div_le (n d : ℕ) (hd : 1 ≤ d) (hnd : d ≤ n) :
    -Tsum (n / d) ≤ -((n : ℝ) / (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ)) +
      Real.log (n : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := Nat.lt_of_lt_of_le (by omega : 0 < d) hnd
    exact_mod_cast this
  have ha1 : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hnd hd
  have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by exact_mod_cast Nat.cast_div_le
  have hsub1 : (n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ) ≤ 1 := by
    have hnat : n < (n / d + 1) * d := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (Nat.succ_le_iff.mp hd)
    have hlt : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hnat
    have hdiv : (n : ℝ) / (d : ℝ) < ((n / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).2 hlt
    linarith
  have hdiff := log_mul_sub_diff_le ((n : ℝ) / d) ((n / d : ℕ) : ℝ) ha1 hle
  have hlogx : Real.log ((n : ℝ) / d) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (div_pos hn_pos hd_pos) (div_le_self hn_pos.le (by exact_mod_cast hd))
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / d) := Real.log_nonneg (ha1.trans hle)
  have hmul : ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) * Real.log ((n : ℝ) / d) ≤ Real.log (n : ℝ) := by
    calc
      ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) * Real.log ((n : ℝ) / d)
          ≤ 1 * Real.log ((n : ℝ) / d) := mul_le_mul_of_nonneg_right hsub1 hlog_nn
      _ ≤ Real.log (n : ℝ) := by linarith
  linarith [Tsum_lower (n / d)]

lemma Tsum_div30_le (n : ℕ) (hn : 30 ≤ n) :
    Tsum (n / 30) ≤ (n : ℝ) / 30 * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30 + Real.log (n : ℝ) + 1 := by
  have ha1 : (1 : ℕ) ≤ n / 30 := Nat.div_pos hn (by omega)
  have ha_pos : (0 : ℝ) < ((n / 30 : ℕ) : ℝ) := by positivity
  have hle : ((n / 30 : ℕ) : ℝ) ≤ (n : ℝ) / 30 := by exact_mod_cast Nat.cast_div_le
  have hmono := x_log_sub_mono (by exact_mod_cast ha1) hle
  have hlog_le : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log ha_pos (hle.trans (div_le_self (by positivity) (by norm_num)))
  have hT := Tsum_upper (n / 30) ha1
  linarith

lemma cheb30_error_bound (n : ℕ) (hn : 30 ≤ n) :
    Tsum n - Tsum (n / 2) - Tsum (n / 3) - Tsum (n / 5) + Tsum (n / 30) ≤
      (9214 / 10000 : ℝ) * (n : ℝ) + 5 * Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 := Tsum_upper n (by omega)
  have h2 := neg_Tsum_div_le n 2 (by omega) (by omega)
  have h3 := neg_Tsum_div_le n 3 (by omega) (by omega)
  have h5 := neg_Tsum_div_le n 5 (by omega) (by omega)
  have h30 := Tsum_div30_le n hn
  norm_num at h2 h3 h5
  have hdiv : ∀ d : ℝ, 0 < d → Real.log ((n : ℝ) / d) = Real.log (n : ℝ) - Real.log d :=
    fun d hd => Real.log_div hn_pos.ne' hd.ne'
  rw [hdiv 2 (by norm_num)] at h2
  rw [hdiv 3 (by norm_num)] at h3
  rw [hdiv 5 (by norm_num)] at h5
  rw [hdiv 30 (by norm_num)] at h30
  have hlog30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog30] at h30
  have hmc := mul_le_mul_of_nonneg_left cheb30_const_lt.le hn_pos.le
  linarith

/-! ### 4. Linear upper bound `psi n ≤ 1.106 * n + 6 * 10^6` -/

lemma psi_le_linear (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤ (1106 / 1000 : ℝ) * (n : ℝ) + (6 * 10 ^ 6 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 10 ^ 6
    · have hmath := Chebyshev.psi_le_const_mul_self (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have hlog4 : Real.log 4 < 2 := by
        have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
        exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)
      have hn_le : (n : ℝ) ≤ 10 ^ 6 := by exact_mod_cast hn
      have h1 : Chebyshev.psi (n : ℝ) ≤ 6 * (n : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have h2 : (6 : ℝ) * (n : ℝ) ≤ (6 * 10 ^ 6 : ℝ) := by linarith
      linarith [show (0 : ℝ) ≤ (1106 / 1000 : ℝ) * (n : ℝ) by positivity]
    · have hn_gt : 10 ^ 6 < n := lt_of_not_ge hn
      have hdiv_lt : n / 6 < n := Nat.div_lt_self (by omega) (by omega)
      have ih6 := ih (n / 6) hdiv_lt
      have hstep := psi_sub_psi_div6_le n
      have herr := cheb30_error_bound n (by omega)
      have hlog_bound : Real.log (n : ℝ) ≤ (n : ℝ) / (100000 : ℝ) + 11 := by
        have hn_pos : (0 : ℝ) < n := by positivity
        have hdiv : Real.log ((n : ℝ) / (100000 : ℝ)) ≤ (n : ℝ) / (100000 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h105lt : Real.log (100000 : ℝ) < 12 := by
          rw [show (100000 : ℝ) = (10 : ℝ) ^ 5 by norm_num, Real.log_pow]
          norm_num
          linarith [log_ten_lt]
        have hadd : Real.log (n : ℝ) = Real.log ((n : ℝ) / (100000 : ℝ)) + Real.log (100000 : ℝ) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp
        linarith
      have h58 : 5 * Real.log (n : ℝ) + 2 ≤ (2 / 10000 : ℝ) * (n : ℝ) := by
        have : (1000000 : ℝ) < n := by exact_mod_cast hn_gt
        linarith
      have hdiv6 : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by exact_mod_cast Nat.cast_div_le
      linarith

/-! ### 5. Double sum and diagonal upper bounds -/

lemma sum_psi_Icc_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, Chebyshev.psi (k : ℝ) ≤
      (1106 / 1000 : ℝ) * ((M : ℝ) * ((M : ℝ) + 1) / 2) + (6 * 10 ^ 6 : ℝ) * (M : ℝ) := by
  have h1 : ∑ k ∈ Finset.Icc 1 M, Chebyshev.psi (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 M, ((1106 / 1000 : ℝ) * (k : ℝ) + (6 * 10 ^ 6 : ℝ)) :=
    Finset.sum_le_sum (fun k _ => psi_le_linear k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc] at h1
  have hsumk : (∑ k ∈ Finset.Icc 1 M, (k : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
    have hnat : (∑ k ∈ Finset.Icc 1 M, k) * 2 = M * (M + 1) := by
      have h0 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp [Finset.mem_range, Finset.mem_Icc]; omega
      have hrange : ∑ k ∈ Finset.Icc 1 M, k = ∑ k ∈ Finset.range (M + 1), k := by
        rw [h0, Finset.sum_insert (by simp), zero_add]
      rw [hrange, Finset.sum_range_id_mul_two]
      simp [mul_comm]
    have hreal : (∑ k ∈ Finset.Icc 1 M, (k : ℝ)) * 2 = (M : ℝ) * ((M : ℝ) + 1) := by
      have hcast : ((∑ k ∈ Finset.Icc 1 M, k : ℕ) : ℝ) * 2 = ((M * (M + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    linarith
  rw [hsumk] at h1
  simp only [nsmul_eq_mul] at h1
  have hcard : (((M + 1 - 1 : ℕ) : ℝ)) = (M : ℝ) := by simp
  rw [hcard] at h1
  linarith

lemma double_vonMangoldt_sum_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (2 * m - 1),
      (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) ≤
      2 * (1106 / 1000 : ℝ) ^ 2 * (N : ℝ) ^ 2 +
      4 * (1106 / 1000 : ℝ) * (6 * 10 ^ 6 : ℝ) * (N : ℝ) +
      (6 * 10 ^ 6 : ℝ) ^ 2 := by
  have hstep1 :
      (∑ m ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (2 * m - 1),
        (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 (2 * N - 1), (Λ a : ℝ) *
        ∑ b ∈ Finset.Icc 1 (2 * N - a), (Λ b : ℝ) := by
    have hlhs :
        (∑ m ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (2 * m - 1),
          (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) =
        ∑ a ∈ Finset.Icc 1 (2 * N - 1), ∑ m ∈ Finset.Icc 1 N,
          if a ≤ 2 * m - 1 then (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) else 0 := by
      have h1 : ∀ m ∈ Finset.Icc 1 N,
          (∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) =
          ∑ a ∈ Finset.Icc 1 (2 * N - 1),
            if a ≤ 2 * m - 1 then (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) else 0 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro _ _; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hlhs]
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [← Finset.sum_filter, Finset.mul_sum]
    let s := (Finset.Icc 1 N).filter (fun m => a ≤ 2 * m - 1)
    have himg : ∑ m ∈ s, (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) =
        ∑ b ∈ s.image (fun m => 2 * m - a), (Λ a : ℝ) * (Λ b : ℝ) := by
      symm
      apply Finset.sum_image
      intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
      omega
    rw [himg]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      rcases hb with ⟨m, hm, rfl⟩
      omega
    · intro b _ _
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hstep2 :
      (∑ a ∈ Finset.Icc 1 (2 * N - 1), (Λ a : ℝ) *
        ∑ b ∈ Finset.Icc 1 (2 * N - a), (Λ b : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 (2 * N - 1),
        (Λ a : ℝ) * ((1106 / 1000 : ℝ) * ((2 * N - a : ℕ) : ℝ) + (6 * 10 ^ 6 : ℝ)) := by
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    rw [← psi_eq_sum_Icc_one (2 * N - a)]
    exact psi_le_linear (2 * N - a)
  have hstep3 :
      (∑ a ∈ Finset.Icc 1 (2 * N - 1),
        (Λ a : ℝ) * ((1106 / 1000 : ℝ) * ((2 * N - a : ℕ) : ℝ) + (6 * 10 ^ 6 : ℝ))) =
      (1106 / 1000 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * N - 1), Chebyshev.psi (k : ℝ) +
      (6 * 10 ^ 6 : ℝ) * Chebyshev.psi ((2 * N - 1 : ℕ) : ℝ) := by
    have hsplit : (∑ a ∈ Finset.Icc 1 (2 * N - 1),
        (Λ a : ℝ) * ((1106 / 1000 : ℝ) * ((2 * N - a : ℕ) : ℝ) + (6 * 10 ^ 6 : ℝ))) =
        (1106 / 1000 : ℝ) * (∑ a ∈ Finset.Icc 1 (2 * N - 1), (Λ a : ℝ) * ((2 * N - a : ℕ) : ℝ)) +
        (6 * 10 ^ 6 : ℝ) * (∑ a ∈ Finset.Icc 1 (2 * N - 1), (Λ a : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [hsplit, ← psi_eq_sum_Icc_one (2 * N - 1)]
    congr 2
    have hk : ∑ k ∈ Finset.Icc 1 (2 * N - 1), Chebyshev.psi (k : ℝ) =
        ∑ k ∈ Finset.Icc 1 (2 * N - 1), ∑ a ∈ Finset.Icc 1 k, (Λ a : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _; exact psi_eq_sum_Icc_one k
    rw [hk]
    have hswap : (∑ k ∈ Finset.Icc 1 (2 * N - 1), ∑ a ∈ Finset.Icc 1 k, (Λ a : ℝ)) =
        ∑ a ∈ Finset.Icc 1 (2 * N - 1), ∑ k ∈ Finset.Icc a (2 * N - 1), (Λ a : ℝ) := by
      have h1 : (∑ k ∈ Finset.Icc 1 (2 * N - 1), ∑ a ∈ Finset.Icc 1 k, (Λ a : ℝ)) =
          ∑ k ∈ Finset.Icc 1 (2 * N - 1), ∑ a ∈ Finset.Icc 1 (2 * N - 1),
            if a ≤ k then (Λ a : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro _ _; rfl
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_Icc] at ha
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro _ _; rfl
    rw [hswap]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
    congr 1
    have : (2 * N - 1 + 1 - a : ℕ) = 2 * N - a := by omega
    rw [this]
  have hsumpsi := sum_psi_Icc_le (2 * N - 1)
  have hpsi2N := psi_le_linear (2 * N - 1)
  have hMle : ((2 * N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * N) 1
  have htri : ((2 * N - 1 : ℕ) : ℝ) * (((2 * N - 1 : ℕ) : ℝ) + 1) / 2 ≤ 2 * (N : ℝ) ^ 2 := by
    have : ((2 * N - 1 : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have h1 : 2 * N - 1 + 1 = 2 * N := by omega
      exact_mod_cast h1.le
    nlinarith [show (0 : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) by positivity]
  have hbound :
      (1106 / 1000 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * N - 1), Chebyshev.psi (k : ℝ) +
      (6 * 10 ^ 6 : ℝ) * Chebyshev.psi ((2 * N - 1 : ℕ) : ℝ) ≤
      2 * (1106 / 1000 : ℝ) ^ 2 * (N : ℝ) ^ 2 +
      4 * (1106 / 1000 : ℝ) * (6 * 10 ^ 6 : ℝ) * (N : ℝ) +
      (6 * 10 ^ 6 : ℝ) ^ 2 := by
    nlinarith
  exact hstep1.trans (hstep2.trans (hstep3.trans_le hbound))

lemma diag_vonMangoldt_sq_sum_le (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (Λ m : ℝ) ^ 2) ≤
      Real.log (max (N : ℝ) 1) * ((1106 / 1000 : ℝ) * (N : ℝ) + (6 * 10 ^ 6 : ℝ)) := by
  have h1 : ∑ m ∈ Finset.Icc 1 N, (Λ m : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 N, Real.log (max (N : ℝ) 1) * (Λ m : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog : (Λ m : ℝ) ≤ Real.log (max (N : ℝ) 1) := by
      calc
        (Λ m : ℝ) ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (max (N : ℝ) 1) :=
          Real.log_le_log hm_pos (le_trans (by exact_mod_cast hm.2) (le_max_left _ _))
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := m)
    nlinarith
  rw [← Finset.mul_sum, ← psi_eq_sum_Icc_one N] at h1
  have hlog_nn : 0 ≤ Real.log (max (N : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
  exact h1.trans (mul_le_mul_of_nonneg_left (psi_le_linear N) hlog_nn)

/-! ### 6. Singular product lower bound from primes 3 and 5 -/

noncomputable def f15 (m : ℕ) : ℝ :=
  (if 3 ∣ m then (2 : ℝ) else 1) * (if 5 ∣ m then (4 / 3 : ℝ) else 1)

lemma prod_filter_ge_f15 (m : ℕ) (hm : 1 ≤ m) :
    f15 m ≤ ∏ p ∈ (2 * m).primeFactors.filter (fun p => 2 < p),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  let S := (2 * m).primeFactors.filter (fun p => 2 < p)
  have hge1 : ∀ p ∈ S, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp_real : (2 : ℝ) < p := by exact_mod_cast hp2
    rw [le_div_iff₀ (by linarith)]
    linarith
  let sub : Finset ℕ := (if 3 ∣ m then {3} else ∅) ∪ (if 5 ∣ m then {5} else ∅)
  have hsub : sub ⊆ S := by
    intro p hp
    simp only [sub, Finset.mem_union] at hp
    rcases hp with h3 | h5
    · split_ifs at h3 with hm3
      · rw [Finset.mem_singleton] at h3; subst h3
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, ?_, by omega⟩, by omega⟩
        exact dvd_mul_of_dvd_right hm3 2
      · simp at h3
    · split_ifs at h5 with hm5
      · rw [Finset.mem_singleton] at h5; subst h5
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, ?_, by omega⟩, by omega⟩
        exact dvd_mul_of_dvd_right hm5 2
      · simp at h5
  have hsdiff : (1 : ℝ) ≤ ∏ p ∈ S \ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    Finset.prod_induction _ (fun x => (1 : ℝ) ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) (le_refl 1)
      (fun p hp => hge1 p (Finset.sdiff_subset hp))
  have hprod_sub : (∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
      ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have hnn : 0 ≤ ∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
      Finset.prod_nonneg fun p hp => le_trans (by norm_num) (hge1 p (hsub hp))
    calc
      ∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2))
          ≤ (∏ p ∈ S \ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
              (∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := le_mul_of_one_le_left hnn hsdiff
      _ = ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := Finset.prod_sdiff hsub
  have hsub_eq : ∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2)) = f15 m := by
    dsimp [sub, f15]
    by_cases hm3 : 3 ∣ m <;> by_cases hm5 : 5 ∣ m <;>
      simp [hm3, hm5] <;> norm_num
  linarith

lemma f15_block_sum (j : ℕ) :
    (320 : ℝ) * (j : ℝ) ≤ ∑ r ∈ Finset.range 15, f15 (15 * j + r) * ((15 * j + r : ℕ) : ℝ) := by
  have hr : ∀ r ∈ Finset.range 15, f15 (15 * j + r) = f15 r := by
    intro r _
    unfold f15
    have h3 : 3 ∣ (15 * j + r) ↔ 3 ∣ r := by omega
    have h5 : 5 ∣ (15 * j + r) ↔ 5 ∣ r := by omega
    simp [h3, h5]
  have hlower : ∑ r ∈ Finset.range 15, f15 (15 * j + r) * ((15 * j + r : ℕ) : ℝ) ≥
      ∑ r ∈ Finset.range 15, f15 r * (15 * (j : ℝ)) := by
    apply Finset.sum_le_sum
    intro r hrm
    rw [hr r hrm]
    have hf : 0 ≤ f15 r := by unfold f15; positivity
    have hcast : (15 * (j : ℝ)) ≤ ((15 * j + r : ℕ) : ℝ) := by
      push_cast; linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
    exact mul_le_mul_of_nonneg_left hcast hf
  have h15 : ∑ r ∈ Finset.range 15, f15 r = (64 / 3 : ℝ) := by
    unfold f15
    norm_num [Finset.sum_range_succ]
  have hid : (∑ r ∈ Finset.range 15, f15 r * (15 * (j : ℝ))) =
      (∑ r ∈ Finset.range 15, f15 r) * (15 * (j : ℝ)) := by
    rw [Finset.sum_mul]
  rw [hid, h15] at hlower
  linarith

/-! ### 7. Counterexample for `WeakGoldbach.symmetric_vonMangoldt_total_with_7_4_margin_above_2e18` -/

lemma sum_symm_le_full (m : ℕ) (hm : 2 ≤ m) :
    2 * ∑ t ∈ Finset.range (m - 1), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) ≤
      (Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) := by
  have hsplit : ∑ t ∈ Finset.range (m - 1), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) =
      (Λ m : ℝ) ^ 2 + ∑ t ∈ Finset.Icc 1 (m - 2), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) := by
    have h0 : Finset.range (m - 1) = insert 0 (Finset.Icc 1 (m - 2)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero, Nat.add_zero]
    ring
  rw [hsplit]
  have hhalf1 : ∑ t ∈ Finset.Icc 1 (m - 2), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) =
      ∑ a ∈ Finset.Icc 2 (m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) := by
    refine Finset.sum_bij (fun t _ => m - t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha
      refine ⟨m - a, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; simp only [Finset.mem_Icc] at ht
      congr 2; omega
  have hhalf2 : ∑ t ∈ Finset.Icc 1 (m - 2), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) =
      ∑ a ∈ Finset.Icc (m + 1) (2 * m - 2), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) := by
    refine Finset.sum_bij (fun t _ => m + t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 h; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha
      refine ⟨a - m, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; simp only [Finset.mem_Icc] at ht
      rw [mul_comm]; congr 2; omega
  have hsub : (Finset.Icc 2 (m - 1)) ∪ {m} ∪ Finset.Icc (m + 1) (2 * m - 2) ⊆
      Finset.Icc 1 (2 * m - 1) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at ha ⊢
    rcases ha with (⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩ <;> omega
  have hdisj1 : Disjoint (Finset.Icc 2 (m - 1)) ({m} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  have hdisj2 : Disjoint (Finset.Icc 2 (m - 1) ∪ {m}) (Finset.Icc (m + 1) (2 * m - 2)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at ha1 ha2
    rcases ha1 with ⟨_, _⟩ | rfl <;> omega
  have hpart : (Λ m : ℝ) ^ 2 +
      (∑ a ∈ Finset.Icc 2 (m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) +
      (∑ a ∈ Finset.Icc (m + 1) (2 * m - 2), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) := by
    have hm_term : (Λ m : ℝ) ^ 2 = (Λ m : ℝ) * (Λ (2 * m - m) : ℝ) := by
      have : 2 * m - m = m := by omega
      rw [this, sq]
    have hsum_union : ∑ a ∈ (Finset.Icc 2 (m - 1) ∪ {m}) ∪ Finset.Icc (m + 1) (2 * m - 2),
        (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) =
        (∑ a ∈ Finset.Icc 2 (m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) +
        (Λ m : ℝ) ^ 2 +
        (∑ a ∈ Finset.Icc (m + 1) (2 * m - 2), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) := by
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, ← hm_term]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun a => (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) hsub (fun _ _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
    linarith
  linarith

private lemma final_gap_contradiction (h :
    (560 : ℝ) * ((10 ^ 24 : ℝ) * ((10 ^ 24 : ℝ) - 1) - (2 * 10 ^ 17 : ℝ) * ((2 * 10 ^ 17 : ℝ) - 1)) ≤
      60 * ((1106 / 1000 : ℝ) * (15 * 10 ^ 24 : ℝ) + (6 * 10 ^ 6 : ℝ)) +
      2 * (1106 / 1000 : ℝ) ^ 2 * (15 * 10 ^ 24 : ℝ) ^ 2 +
      4 * (1106 / 1000 : ℝ) * (6 * 10 ^ 6 : ℝ) * (15 * 10 ^ 24 : ℝ) +
      (6 * 10 ^ 6 : ℝ) ^ 2) : False := by
  norm_num at h

private lemma false_7_4_full_aux (J0 Q : ℕ) (hJ0 : 1 ≤ J0) (hJQ : J0 < Q)
    (hJ0_big : 2 * 10 ^ 18 < 15 * J0)
    (hlogN : Real.log (max ((15 * Q : ℕ) : ℝ) 1) ≤ 60)
    (Hfull : ∀ (m : Nat), 2 * 10 ^ 18 < m →
      (7 / 2 : Real) * Finset.prod ((2 * m).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : Real) - 1) / ((p : Real) - 2)) * (m : Real) ≤
        (Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) :
    (560 : ℝ) * ((Q : ℝ) * ((Q : ℝ) - 1) - (J0 : ℝ) * ((J0 : ℝ) - 1)) ≤
      60 * ((1106 / 1000 : ℝ) * ((15 * Q : ℕ) : ℝ) + (6 * 10 ^ 6 : ℝ)) +
      2 * (1106 / 1000 : ℝ) ^ 2 * ((15 * Q : ℕ) : ℝ) ^ 2 +
      4 * (1106 / 1000 : ℝ) * (6 * 10 ^ 6 : ℝ) * ((15 * Q : ℕ) : ℝ) +
      (6 * 10 ^ 6 : ℝ) ^ 2 := by
  let N : ℕ := 15 * Q
  have hlhs_low :
      (560 : ℝ) * ((Q : ℝ) * ((Q : ℝ) - 1) - (J0 : ℝ) * ((J0 : ℝ) - 1)) ≤
      ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range 15,
        (7 / 2 : ℝ) * Finset.prod ((2 * (15 * j + r)).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((15 * j + r : ℕ) : ℝ) := by
    have hblock : ∀ j ∈ Finset.Ico J0 Q,
        (1120 : ℝ) * (j : ℝ) ≤ ∑ r ∈ Finset.range 15,
          (7 / 2 : ℝ) * Finset.prod ((2 * (15 * j + r)).primeFactors.filter (fun p => 2 < p))
            (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((15 * j + r : ℕ) : ℝ) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h1 : ∀ r ∈ Finset.range 15,
          (7 / 2 : ℝ) * (f15 (15 * j + r) * ((15 * j + r : ℕ) : ℝ)) ≤
          (7 / 2 : ℝ) * Finset.prod ((2 * (15 * j + r)).primeFactors.filter (fun p => 2 < p))
            (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((15 * j + r : ℕ) : ℝ) := by
        intro r _
        have hm1 : 1 ≤ 15 * j + r := by omega
        have hf := prod_filter_ge_f15 (15 * j + r) hm1
        have hmul := mul_le_mul_of_nonneg_right hf (by positivity : (0 : ℝ) ≤ ((15 * j + r : ℕ) : ℝ))
        nlinarith
      have hsum := Finset.sum_le_sum h1
      rw [← Finset.mul_sum] at hsum
      have hb := f15_block_sum j
      linarith
    have hsum := Finset.sum_le_sum hblock
    rw [← Finset.mul_sum] at hsum
    have hIco : ∑ j ∈ Finset.Ico J0 Q, (j : ℝ) =
        ((Q : ℝ) * ((Q : ℝ) - 1) - (J0 : ℝ) * ((J0 : ℝ) - 1)) / 2 := by
      have hsub : Finset.Ico J0 Q ∪ Finset.range J0 = Finset.range Q := by
        ext j; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]; omega
      have hdisj : Disjoint (Finset.Ico J0 Q) (Finset.range J0) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Ico, Finset.mem_range] at h1 h2; omega
      have hsum_range : ∀ M : ℕ, 1 ≤ M →
          (2 : ℝ) * ∑ j ∈ Finset.range M, (j : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
        intro M hM
        have hnat : (2 : ℕ) * ∑ j ∈ Finset.range M, j = M * (M - 1) := by
          linarith [Finset.sum_range_id_mul_two M]
        have hreal : (2 : ℝ) * ∑ j ∈ Finset.range M, (j : ℝ) =
            ((2 * ∑ j ∈ Finset.range M, j : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hreal, hnat, Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one]
      have hadd := Finset.sum_union hdisj (f := fun j : ℕ => (j : ℝ))
      rw [hsub] at hadd
      have hQ := hsum_range Q (by omega)
      have hJ := hsum_range J0 hJ0
      have h2 : (2 : ℝ) * ∑ j ∈ Finset.Ico J0 Q, (j : ℝ) =
          (Q : ℝ) * ((Q : ℝ) - 1) - (J0 : ℝ) * ((J0 : ℝ) - 1) := by
        rw [← hQ, ← hJ, hadd]; ring
      linarith [h2]
    rw [hIco] at hsum
    linarith
  have hmid :
      ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range 15,
        (7 / 2 : ℝ) * Finset.prod ((2 * (15 * j + r)).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((15 * j + r : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 N,
        ((Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) := by
    have hinj : ∀ j ∈ Finset.Ico J0 Q, ∀ r ∈ Finset.range 15,
        (7 / 2 : ℝ) * Finset.prod ((2 * (15 * j + r)).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((15 * j + r : ℕ) : ℝ) ≤
        (Λ (15 * j + r) : ℝ) ^ 2 +
          ∑ a ∈ Finset.Icc 1 (2 * (15 * j + r) - 1), (Λ a : ℝ) * (Λ (2 * (15 * j + r) - a) : ℝ) := by
      intro j hj r _
      rw [Finset.mem_Ico] at hj
      have hm_gt : 2 * 10 ^ 18 < 15 * j + r := by omega
      have hm_ge : 2 ≤ 15 * j + r := by omega
      exact Hfull (15 * j + r) hm_gt
    have hsum1 : ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range 15,
        (7 / 2 : ℝ) * Finset.prod ((2 * (15 * j + r)).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((15 * j + r : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range 15,
          ((Λ (15 * j + r) : ℝ) ^ 2 +
            ∑ a ∈ Finset.Icc 1 (2 * (15 * j + r) - 1),
              (Λ a : ℝ) * (Λ (2 * (15 * j + r) - a) : ℝ)) :=
      Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun r hr => hinj j hj r hr))
    let f : ℕ → ℝ := fun m =>
      (Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)
    have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m =>
      add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
    have hmap : ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range 15, f (15 * j + r) ≤
        ∑ m ∈ Finset.Icc 1 N, f m := by
      have hrow : ∀ j ∈ Finset.Ico J0 Q,
          ∑ r ∈ Finset.range 15, f (15 * j + r) =
            ∑ m ∈ (Finset.range 15).image (fun r => 15 * j + r), f m := by
        intro j _
        rw [Finset.sum_image]
        intro r1 _ r2 _ heq; dsimp only at heq; omega
      have hbi : ∑ j ∈ Finset.Ico J0 Q, ∑ m ∈ (Finset.range 15).image (fun r => 15 * j + r), f m =
          ∑ m ∈ (Finset.Ico J0 Q).biUnion (fun j => (Finset.range 15).image (fun r => 15 * j + r)), f m := by
        symm
        apply Finset.sum_biUnion
        intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_image, Finset.mem_range] at hm1 hm2
        rcases hm1 with ⟨r1, hr1, rfl⟩
        rcases hm2 with ⟨r2, hr2, heq⟩
        exact hne (by omega)
      rw [Finset.sum_congr rfl hrow, hbi]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_range] at hm
        rcases hm with ⟨j, hj, r, hr, rfl⟩
        simp only [Finset.mem_Icc]
        dsimp [N]
        omega
      · intro m _ _; exact hf_nn m
    exact hsum1.trans hmap
  have hdiag := diag_vonMangoldt_sq_sum_le N
  have hdbl := double_vonMangoldt_sum_le N (by dsimp [N]; omega)
  have hrhs_up :
      ∑ m ∈ Finset.Icc 1 N,
        ((Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) ≤
      60 * ((1106 / 1000 : ℝ) * (N : ℝ) + (6 * 10 ^ 6 : ℝ)) +
      2 * (1106 / 1000 : ℝ) ^ 2 * (N : ℝ) ^ 2 +
      4 * (1106 / 1000 : ℝ) * (6 * 10 ^ 6 : ℝ) * (N : ℝ) +
      (6 * 10 ^ 6 : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ m ∈ Finset.Icc 1 N, (Λ m : ℝ) ^ 2) ≤
        60 * ((1106 / 1000 : ℝ) * (N : ℝ) + (6 * 10 ^ 6 : ℝ)) := by
      have hnn : 0 ≤ (1106 / 1000 : ℝ) * (N : ℝ) + (6 * 10 ^ 6 : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_right hlogN hnn
      exact hdiag.trans hm
    linarith
  exact hlhs_low.trans (hmid.trans hrhs_up)

theorem false_7_4_full
    (Hfull : ∀ (m : Nat), 2 * 10 ^ 18 < m →
      (7 / 2 : Real) * Finset.prod ((2 * m).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : Real) - 1) / ((p : Real) - 2)) * (m : Real) ≤
        (Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) : False := by
  have hlogN : Real.log (max ((15 * 10 ^ 24 : ℕ) : ℝ) 1) ≤ 60 := by
    have hmax : max ((15 * 10 ^ 24 : ℕ) : ℝ) 1 = ((15 * 10 ^ 24 : ℕ) : ℝ) :=
      max_eq_left (by norm_num)
    rw [hmax]
    have hexp : ((15 * 10 ^ 24 : ℕ) : ℝ) ≤ Real.exp 60 := by
      have hexp10 : (20000 : ℝ) ≤ Real.exp 10 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 15
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hpow : (20000 : ℝ) ^ 6 ≤ (Real.exp 10) ^ 6 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      have hN_le : ((15 * 10 ^ 24 : ℕ) : ℝ) ≤ 64000000000000000000000000 := by norm_num
      exact hN_le.trans hpow
    exact (Real.log_le_iff_le_exp (by norm_num)).2 hexp
  have hchain := false_7_4_full_aux (2 * 10 ^ 17) (10 ^ 24)
    (by norm_num) (by norm_num) (by norm_num) hlogN Hfull
  norm_num at hchain

theorem false_7_4_total
    (H : ∀ (m : Nat), 2 * 10 ^ 18 < m →
      (7 / 4 : Real) * Finset.prod ((2 * m).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : Real) - 1) / ((p : Real) - 2)) * (m : Real) ≤
        Finset.sum (Finset.range (m - 1))
          (fun t => (ArithmeticFunction.vonMangoldt (m - t) : Real) *
            (ArithmeticFunction.vonMangoldt (m + t) : Real))) : False := by
  apply false_7_4_full
  intro m hm
  have hH := H m hm
  have hs := sum_symm_le_full m (by omega)
  linarith


theorem false_7_4_diag
    (H : ∀ (m : ℕ), 2 * 10 ^ 18 < m →
      (7 / 4 : ℝ) *
          (∏ p ∈ (2 * m).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (m : ℝ)
        + ((Λ m : ℝ) ^ 2) / 2
        ≤ ∑ t ∈ Finset.range (m - 1), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ)) : False := by
  apply false_7_4_total
  intro m hm
  have h1 := H m hm
  have hsq : 0 ≤ ((Λ m : ℝ) ^ 2) / 2 := by positivity
  have hfilt : (2 * m).primeFactors.filter (2 < ·) = (2 * m).primeFactors.filter (fun p => 2 < p) := rfl
  rw [← hfilt]
  linarith

end WeakGoldbach74MarginDisproof

theorem solution :
    ¬ (∀ (m : ℕ), 2 * 10 ^ 18 < m →
      (7 / 4 : ℝ) *
          (∏ p ∈ (2 * m).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (m : ℝ)
        + ((ArithmeticFunction.vonMangoldt m : ℝ) ^ 2) / 2
        ≤ ∑ t ∈ Finset.range (m - 1),
            (ArithmeticFunction.vonMangoldt (m - t) : ℝ) *
              (ArithmeticFunction.vonMangoldt (m + t) : ℝ)) :=
  WeakGoldbach74MarginDisproof.false_7_4_diag
