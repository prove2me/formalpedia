-- Prove2me | solution 1 for RGGThreshold.rbt_f3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:19.533969+00:00
-- url     : https://prove2.me/submissions/670f45f5-95e4-4c41-816f-6576d5c2f381

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf
import Theorems.hex_3b.hex_30.Thm_RGGThreshold_rbg_f3est

open MeasureTheory Filter Topology
namespace RBGM
open RGGThreshold

lemma log_le_sqrt_mul (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : 0 < k) :
    Real.log x ≤ k * x ^ (1 / (k : ℝ)) := by
  have hy : 0 < x ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / (k : ℝ))) ≤ x ^ (1 / (k : ℝ)) - 1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx] at h1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : Real.log x = k * (1 / (k : ℝ) * Real.log x) := by field_simp
  rw [this]
  nlinarith
lemma logd_le (k : ℕ) (n d : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Real.log d ^ k ≤ (8 * Real.log n) ^ k + (4 * k) ^ k * Real.sqrt d / n ^ 2 := by
  have hLd : 0 ≤ Real.log d := Real.log_nonneg hd
  have hLn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp; positivity
  by_cases hcase : d ≤ n ^ 8
  · have : Real.log d ≤ 8 * Real.log n := by
      have := Real.log_le_log hd0 hcase
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 : Real.log d ^ k ≤ (8 * Real.log n) ^ k := pow_le_pow_left₀ hLd this k
    have : 0 ≤ (4 * (k : ℝ)) ^ k * Real.sqrt d / n ^ 2 := by positivity
    linarith
  · push Not at hcase
    have h4k : 0 < 4 * k := by omega
    have hl := log_le_sqrt_mul d hd0 (4 * k) h4k
    push_cast at hl
    have hpow : Real.log d ^ k ≤ ((4 * k : ℝ) * d ^ (1 / (4 * k : ℝ))) ^ k :=
      pow_le_pow_left₀ hLd hl k
    have hq : ((4 * k : ℝ) * d ^ (1 / (4 * k : ℝ))) ^ k = (4 * k : ℝ) ^ k * d ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (d ^ (1 / (4 * k : ℝ))), ← Real.rpow_mul hd0.le]
      congr 2
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
    have hd14 : 0 < d ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd0 _
    have hn2 : n ^ 2 ≤ d ^ (1 / 4 : ℝ) := by
      have h8 : (n ^ 2) ^ (4 : ℝ) ≤ d := by
        have : (n ^ 2) ^ (4 : ℝ) = n ^ 8 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
        rw [this]; exact hcase.le
      have := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        Real.rpow_one] at this
    have hsq : d ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) = Real.sqrt d := by
      rw [← Real.rpow_add hd0, Real.sqrt_eq_rpow]; norm_num
    have hkey : d ^ (1 / 4 : ℝ) ≤ Real.sqrt d / n ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← hsq]
      exact mul_le_mul_of_nonneg_left hn2 hd14.le
    have : Real.log d ^ k ≤ (4 * k : ℝ) ^ k * (Real.sqrt d / n ^ 2) := by
      rw [hq] at hpow
      exact le_trans hpow (mul_le_mul_of_nonneg_left hkey (by positivity))
    have h8 : 0 ≤ (8 * Real.log n) ^ k := by positivity
    rw [mul_div_assoc]
    linarith
lemma eventually_logpow_le (c : ℝ) (a : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * Real.log n ^ a ≤ n := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 a one_ne_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n ^ a / (1 * (n : ℝ) + 0)) atTop (𝓝 0) :=
    h.comp tendsto_natCast_atTop_atTop
  have hc : (0 : ℝ) < 1 / (|c| + 1) := by positivity
  have h3 := (h2.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h3
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h4, h5⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [one_mul, add_zero] at h4
  rw [div_lt_iff₀ hn0] at h4
  have hL : 0 ≤ Real.log n ^ a := pow_nonneg (Real.log_natCast_nonneg n) a
  have : Real.log n ^ a * (|c| + 1) ≤ n := by
    have hcp : (0 : ℝ) < |c| + 1 := by positivity
    have e : 1 / (|c| + 1) * (n : ℝ) * (|c| + 1) = n := by field_simp
    have := mul_lt_mul_of_pos_right h4 hcp
    linarith
  have hc' : c ≤ |c| + 1 := by linarith [le_abs_self c]
  nlinarith
lemma log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
lemma range_facts (C : ℝ) (B : ℕ) (n : ℕ) (p : ℝ) (d : ℕ) (hn : 3 ≤ n) (hC : 1 ≤ C)
    (hR : RbtRange C B n p d) :
    0 < p ∧ p ≤ 1 / 3 ∧ 1 ≤ (n : ℝ) * p ^ 5 ∧ Real.log n ^ (5 * B) ≤ (n : ℝ) * p ^ 5 ∧
      C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d ∧ (n : ℝ) ^ 3 * p ^ 3 ≤ d ∧
      (n : ℝ) ^ 12 ≤ (d : ℝ) ^ 5 ∧ 3 ≤ d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hLB : 1 ≤ Real.log n ^ B := one_le_pow₀ hL1
  have hr : (0 : ℝ) < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hr (by linarith)) h1
  have hr5 : ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 5 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    exact Real.rpow_neg_one _
  have hp5 : (n : ℝ)⁻¹ * Real.log n ^ (5 * B) ≤ p ^ 5 := by
    have := pow_le_pow_left₀ (by positivity) h1 5
    rw [mul_pow, hr5, ← pow_mul, mul_comm B 5] at this
    exact this
  have hnp : Real.log n ^ (5 * B) ≤ (n : ℝ) * p ^ 5 := by
    have := mul_le_mul_of_nonneg_left hp5 hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at this
    exact this
  have hd5 : (n : ℝ) ^ 12 ≤ (d : ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by positivity) h4 5
    rw [← Real.rpow_natCast ((n : ℝ) ^ (12 / 5 : ℝ)), ← Real.rpow_mul hn0.le] at this
    norm_num at this
    exact_mod_cast this
  have hd3 : 3 ≤ d := by
    have h12 : (3 : ℝ) ^ 12 ≤ (n : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 12
    have : (3 : ℝ) ^ 5 ≤ (d : ℝ) ^ 5 := by nlinarith
    have : (3 : ℝ) ≤ d := (pow_le_pow_iff_left₀ (by norm_num) (Nat.cast_nonneg _) (by norm_num)).mp this
    exact_mod_cast this
  exact ⟨hp0, h2, le_trans (one_le_pow₀ hL1) hnp, hnp, h3, h5, hd5, hd3⟩
lemma le_sqrt_of_sq {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha] at this
lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]
lemma rpow_five_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_two,
    Real.sqrt_eq_rpow]
lemma Rerr_eq (n d : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    Rerr n d p = n * Real.sqrt n * Real.sqrt p / d +
      ((n : ℝ) ^ 3 * p ^ 2 + (n : ℝ) ^ 2 * Real.sqrt n) / (d * Real.sqrt d) +
      (n : ℝ) ^ 4 * p ^ 2 / (d : ℝ) ^ 2 := by
  unfold Rerr
  rw [rpow_three_halves _ (Nat.cast_nonneg n), rpow_five_halves _ (Nat.cast_nonneg n),
    rpow_three_halves _ (Nat.cast_nonneg d), ← Real.sqrt_eq_rpow]
lemma d_facts (S : ℝ) (hS : 1 ≤ S) (B : ℕ) (n : ℕ) (p : ℝ) (d : ℕ) (hn : 3 ≤ n)
    (hR : RbtRange (S ^ 2) B n p d) :
    0 < p ∧ p ≤ 1 / 3 ∧ 1 ≤ (n : ℝ) * p ∧ 1 ≤ p * Real.sqrt n ∧
      (∀ c : ℝ, ∀ a : ℕ, c ≤ S ^ 2 → a ≤ B → c * Real.log n ^ a * ((n : ℝ) ^ 2 * p) ≤ d) ∧
      (∀ c : ℝ, ∀ a : ℕ, c ≤ S → a ≤ B → c * Real.log n ^ a * (n : ℝ) ^ 2 ≤ d) ∧
      (n : ℝ) ^ 3 * p ^ 3 ≤ d ∧ 3 ≤ d := by
  have hS1 : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  obtain ⟨hp0, hp1, hn1, hnp, hD1, hd3', hd5, hd3⟩ := range_facts (S ^ 2) B n p d hn hS1 hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hLB : 1 ≤ Real.log n ^ B := one_le_pow₀ hL1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp1' : p ≤ 1 := by linarith
  have hp5p : p ^ 5 ≤ p := by
    calc p ^ 5 = p * p ^ 4 := by ring
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp1') hp0.le
      _ = p := by ring
  have hp52 : p ^ 5 ≤ p ^ 2 := by
    calc p ^ 5 = p ^ 2 * p ^ 3 := by ring
      _ ≤ p ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp1') (by positivity)
      _ = p ^ 2 := by ring
  have hnp1 : 1 ≤ (n : ℝ) * p := le_trans hn1 (mul_le_mul_of_nonneg_left hp5p hn0.le)
  have hnp2 : 1 ≤ (n : ℝ) * p ^ 2 := le_trans hn1 (mul_le_mul_of_nonneg_left hp52 hn0.le)
  have hpsn : 1 ≤ p * Real.sqrt n := by
    have : p * Real.sqrt n = Real.sqrt (n * p ^ 2) := by
      rw [Real.sqrt_mul hn0.le, Real.sqrt_sq hp0.le, mul_comm]
    rw [this, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hnp2
  have hpd : (n : ℝ) ^ 2 * Real.log n ^ B ≤ p * d := by
    have h1 : Real.log n ^ (5 * B) * (d : ℝ) ^ 5 ≤ (n : ℝ) * p ^ 5 * (d : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_right hnp (by positivity)
    have h2 : Real.log n ^ (5 * B) * (n : ℝ) ^ 12 ≤ Real.log n ^ (5 * B) * (d : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hd5 (by positivity)
    have h3 : ((n : ℝ) ^ 2 * Real.log n ^ B) ^ 5 * (n : ℝ) ^ 2 ≤
        Real.log n ^ (5 * B) * (n : ℝ) ^ 12 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm B 5]
      have : (n : ℝ) ^ 10 * Real.log n ^ (5 * B) * (n : ℝ) ^ 2 =
          Real.log n ^ (5 * B) * (n : ℝ) ^ 12 := by ring
      rw [show 2 * 5 = 10 by norm_num, this]
    have h4 : ((n : ℝ) ^ 2 * Real.log n ^ B) ^ 5 * 1 ≤ ((n : ℝ) ^ 2 * Real.log n ^ B) ^ 5 *
        (n : ℝ) := mul_le_mul_of_nonneg_left hn1' (by positivity)
    have h5 : ((n : ℝ) ^ 2 * Real.log n ^ B) ^ 5 * (n : ℝ) ≤ (p * d) ^ 5 * (n : ℝ) := by
      have hn2 : ((n : ℝ) ^ 2 * Real.log n ^ B) ^ 5 * (n : ℝ) ^ 2 ≤
          (p * d) ^ 5 * (n : ℝ) * n := by
        have : (n : ℝ) * p ^ 5 * (d : ℝ) ^ 5 = (p * d) ^ 5 * n := by ring
        nlinarith
      have : ((n : ℝ) ^ 2 * Real.log n ^ B) ^ 5 * (n : ℝ) ^ 2 =
          ((n : ℝ) ^ 2 * Real.log n ^ B) ^ 5 * (n : ℝ) * n := by ring
      rw [this] at hn2
      exact le_of_mul_le_mul_right hn2 hn0
    have h6 : ((n : ℝ) ^ 2 * Real.log n ^ B) ^ 5 ≤ (p * d) ^ 5 := by
      have := le_of_mul_le_mul_right h5 hn0
      exact this
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h6
  have hD3 : S * (n : ℝ) ^ 2 * Real.log n ^ B ≤ d := by
    have h1 : (S * (n : ℝ) ^ 2 * Real.log n ^ B) ^ 2 ≤ (d : ℝ) ^ 2 := by
      have a : S ^ 2 * (n : ℝ) ^ 2 * Real.log n ^ B * ((n : ℝ) ^ 2 * Real.log n ^ B) ≤
          S ^ 2 * (n : ℝ) ^ 2 * Real.log n ^ B * (p * d) :=
        mul_le_mul_of_nonneg_left hpd (by positivity)
      have b : S ^ 2 * (n : ℝ) ^ 2 * p * Real.log n ^ B * d ≤ (d : ℝ) * d :=
        mul_le_mul_of_nonneg_right hD1 hd0.le
      have : (S * (n : ℝ) ^ 2 * Real.log n ^ B) ^ 2 =
          S ^ 2 * (n : ℝ) ^ 2 * Real.log n ^ B * ((n : ℝ) ^ 2 * Real.log n ^ B) := by ring
      rw [this]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hd0.le (by norm_num)).mp h1
  refine ⟨hp0, hp1, hnp1, hpsn, ?_, ?_, hd3', by exact_mod_cast hd3⟩
  · intro c a hc ha
    have hLa : Real.log n ^ a ≤ Real.log n ^ B := pow_le_pow_right₀ hL1 ha
    have hX : 0 ≤ Real.log n ^ a * ((n : ℝ) ^ 2 * p) := by positivity
    calc c * Real.log n ^ a * ((n : ℝ) ^ 2 * p) = c * (Real.log n ^ a * ((n : ℝ) ^ 2 * p)) := by
          ring
      _ ≤ S ^ 2 * (Real.log n ^ a * ((n : ℝ) ^ 2 * p)) := mul_le_mul_of_nonneg_right hc hX
      _ ≤ S ^ 2 * (Real.log n ^ B * ((n : ℝ) ^ 2 * p)) := by gcongr
      _ = S ^ 2 * (n : ℝ) ^ 2 * p * Real.log n ^ B := by ring
      _ ≤ d := hD1
  · intro c a hc ha
    have hLa : Real.log n ^ a ≤ Real.log n ^ B := pow_le_pow_right₀ hL1 ha
    have hX : 0 ≤ Real.log n ^ a * (n : ℝ) ^ 2 := by positivity
    calc c * Real.log n ^ a * (n : ℝ) ^ 2 = c * (Real.log n ^ a * (n : ℝ) ^ 2) := by ring
      _ ≤ S * (Real.log n ^ a * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hc hX
      _ ≤ S * (Real.log n ^ B * (n : ℝ) ^ 2) := by gcongr
      _ = S * (n : ℝ) ^ 2 * Real.log n ^ B := by ring
      _ ≤ d := hD3
noncomputable def Rr (n p d : ℝ) : ℝ :=
  n * Real.sqrt n * Real.sqrt p / d + (n ^ 3 * p ^ 2 + n ^ 2 * Real.sqrt n) / (d * Real.sqrt d) +
    n ^ 4 * p ^ 2 / d ^ 2
section Fin
variable (n p d : ℝ) (hn1 : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hd1 : 1 ≤ d)
  (hpsn : 1 ≤ p * Real.sqrt n)
include hn1 hp0 hp1 hd1 hpsn
lemma Rr_parts : 0 ≤ n * Real.sqrt n * Real.sqrt p / d ∧
    0 ≤ (n ^ 3 * p ^ 2 + n ^ 2 * Real.sqrt n) / (d * Real.sqrt d) ∧ 0 ≤ n ^ 4 * p ^ 2 / d ^ 2 := by
  refine ⟨by positivity, by positivity, by positivity⟩
lemma fin_Y1 :
    (n * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d) * (n ^ 2 * p / d)
      ≤ 3 * Rr n p d := by
  obtain ⟨r1, r2, r3⟩ := Rr_parts n p d hn1 hp0 hp1 hd1 hpsn
  have hd0 : 0 < d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsnn : Real.sqrt n ≤ n := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have e : (n * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d) *
      (n ^ 2 * p / d) = n ^ 3 * p ^ 2 / (d * Real.sqrt d) + n ^ 3 * Real.sqrt n * p / d ^ 2 +
        n ^ 2 * Real.sqrt n * p ^ 2 / (d * Real.sqrt d) := by
    field_simp
  rw [e]
  have t1 : n ^ 3 * p ^ 2 / (d * Real.sqrt d) ≤ Rr n p d := by
    unfold Rr
    have : n ^ 3 * p ^ 2 / (d * Real.sqrt d) ≤ (n ^ 3 * p ^ 2 + n ^ 2 * Real.sqrt n) / (d * Real.sqrt d) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg n]) (by positivity)
    linarith
  have t2 : n ^ 3 * Real.sqrt n * p / d ^ 2 ≤ Rr n p d := by
    unfold Rr
    have a : Real.sqrt n ≤ n * p := by
      have := mul_le_mul_of_nonneg_left hpsn hsn.le
      have e2 : Real.sqrt n * (p * Real.sqrt n) = p * n := by
        rw [mul_comm p, ← mul_assoc, Real.mul_self_sqrt (by linarith)]; ring
      linarith
    have : n ^ 3 * Real.sqrt n * p / d ^ 2 ≤ n ^ 4 * p ^ 2 / d ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_left a (show 0 ≤ n ^ 3 * p by positivity)
      nlinarith
    linarith
  have t3 : n ^ 2 * Real.sqrt n * p ^ 2 / (d * Real.sqrt d) ≤ Rr n p d := by
    have : n ^ 2 * Real.sqrt n * p ^ 2 / (d * Real.sqrt d) ≤ n ^ 3 * p ^ 2 / (d * Real.sqrt d) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_left hsnn (show 0 ≤ n ^ 2 * p ^ 2 by positivity)
      nlinarith
    linarith
  linarith
lemma fin_Y2 :
    (n * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d) * (n ^ 2 * p / d) *
      (Real.sqrt d / n ^ 2) ≤ 3 * Rr n p d := by
  obtain ⟨r1, r2, r3⟩ := Rr_parts n p d hn1 hp0 hp1 hd1 hpsn
  have hd0 : 0 < d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsd1 : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hd1
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn1
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hpsp : p ≤ Real.sqrt p := by
    rw [Real.le_sqrt hp0.le hp0.le]; nlinarith
  have hsnn : Real.sqrt n ≤ n := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hnsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hdsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have e : (n * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d) *
      (n ^ 2 * p / d) * (Real.sqrt d / n ^ 2) =
      n * p ^ 2 / d + n * Real.sqrt n * p / (d * Real.sqrt d) + Real.sqrt n * p ^ 2 / d := by
    field_simp
    linear_combination (n * Real.sqrt n) * hdsq
  rw [e]
  have base : n * Real.sqrt n * Real.sqrt p / d ≤ Rr n p d := by unfold Rr; linarith
  have t1 : n * p ^ 2 / d ≤ Rr n p d := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hd0.le) base
    have a : p ^ 2 ≤ Real.sqrt p := by nlinarith
    have b : n * p ^ 2 ≤ n * Real.sqrt p := mul_le_mul_of_nonneg_left a (by linarith)
    have c : n * Real.sqrt p ≤ n * Real.sqrt n * Real.sqrt p := by
      have := mul_le_mul_of_nonneg_left hsn1 (show 0 ≤ n * Real.sqrt p by positivity)
      linarith
    linarith
  have t2 : n * Real.sqrt n * p / (d * Real.sqrt d) ≤ Rr n p d := by
    refine le_trans ?_ base
    rw [div_le_div_iff₀ (by positivity) hd0]
    have a : p ≤ Real.sqrt p * Real.sqrt d := by nlinarith
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ n * Real.sqrt n * d by positivity)
    nlinarith
  have t3 : Real.sqrt n * p ^ 2 / d ≤ Rr n p d := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hd0.le) base
    have a : p ^ 2 ≤ Real.sqrt p := by nlinarith
    have b : Real.sqrt n * p ^ 2 ≤ Real.sqrt n * Real.sqrt p := mul_le_mul_of_nonneg_left a hsn.le
    have c : Real.sqrt n * Real.sqrt p ≤ n * Real.sqrt n * Real.sqrt p := by
      have := mul_le_mul_of_nonneg_right hn1 (show 0 ≤ Real.sqrt n * Real.sqrt p by positivity)
      linarith
    linarith
  linarith
end Fin
lemma rbtB_sq (d : ℕ) (hd : 0 < d) : rbtB d ^ 2 = 100 * (Real.log d / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have : 0 ≤ Real.log d / d := div_nonneg (Real.log_natCast_nonneg d) hd0.le
  unfold rbtB; rw [mul_pow, Real.sq_sqrt this]; norm_num
lemma rbtB_nonneg (d : ℕ) : 0 ≤ rbtB d := by unfold rbtB; positivity
lemma delta1_le (n d : ℕ) (p : ℝ) (hn : 3 ≤ n) (hd : 3 ≤ d) (hp0 : 0 < p) (C' Cp : ℝ)
    (hCp : C' ≤ Cp) (hCp0 : 0 ≤ Cp) (B' : ℕ) (R Aa : ℝ) (hR0 : 0 ≤ R) (hA0 : 0 ≤ Aa)
    (hR : R ≤ C' * Real.log n ^ B' * rbtR0 n p d)
    (hA : Aa ≤ C' * Real.log n ^ B' * Real.log d ^ B' * rbtA0 n p d) :
    rbtB d ^ 2 * R + rbtB d * Aa ≤ 110 * Cp * Real.log n ^ B' * Real.log d ^ (B' + 1) *
      (n * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hL0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hLd1 : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le hd0]
    have := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR0' : 0 ≤ rbtR0 n p d := by unfold rbtR0; positivity
  have hA0' : 0 ≤ rbtA0 n p d := by unfold rbtA0; positivity
  have hb2 := rbtB_sq d (by omega)
  have hb : rbtB d = 10 * Real.sqrt (Real.log d) / Real.sqrt d := by
    unfold rbtB; rw [Real.sqrt_div (by linarith)]; ring
  have h1 : rbtB d ^ 2 * R ≤ 100 * Cp * Real.log n ^ B' * Real.log d *
      (n * p / Real.sqrt d + n * Real.sqrt n / d) := by
    rw [hb2]
    have a : R ≤ Cp * Real.log n ^ B' * rbtR0 n p d := by
      refine le_trans hR ?_
      have := mul_le_mul_of_nonneg_right hCp (show 0 ≤ Real.log n ^ B' * rbtR0 n p d by positivity)
      linarith
    have b : 100 * (Real.log d / d) * R ≤ 100 * (Real.log d / d) * (Cp * Real.log n ^ B' * rbtR0 n p d) :=
      mul_le_mul_of_nonneg_left a (by positivity)
    refine le_trans b (le_of_eq ?_)
    unfold rbtR0
    rw [Real.sqrt_div hn0.le]
    have hds : (d : ℝ) = Real.sqrt d ^ 2 := (Real.sq_sqrt hd0.le).symm
    generalize Real.log (d : ℝ) = l
    generalize Real.sqrt d = s at hds hsd ⊢
    rw [hds]
    field_simp
  have h2 : rbtB d * Aa ≤ 10 * Cp * Real.log n ^ B' * (Real.log d ^ B' * Real.sqrt (Real.log d)) *
      (p * Real.sqrt n / Real.sqrt d + n * Real.sqrt n / d) := by
    have a : Aa ≤ Cp * Real.log n ^ B' * Real.log d ^ B' * rbtA0 n p d := by
      refine le_trans hA ?_
      have := mul_le_mul_of_nonneg_right hCp
        (show 0 ≤ Real.log n ^ B' * Real.log d ^ B' * rbtA0 n p d by positivity)
      linarith
    have b : rbtB d * Aa ≤ rbtB d * (Cp * Real.log n ^ B' * Real.log d ^ B' * rbtA0 n p d) :=
      mul_le_mul_of_nonneg_left a (rbtB_nonneg d)
    refine le_trans b (le_of_eq ?_)
    rw [hb]; unfold rbtA0
    have hds : (d : ℝ) = Real.sqrt d ^ 2 := (Real.sq_sqrt hd0.le).symm
    generalize Real.log (d : ℝ) = l
    generalize Real.sqrt d = s at hds hsd ⊢
    rw [hds]
    field_simp
  have hk1 : Real.log d ≤ Real.log d ^ (B' + 1) := by
    calc Real.log d = Real.log d ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hLd1 (by omega)
  have hk2 : Real.log d ^ B' * Real.sqrt (Real.log d) ≤ Real.log d ^ (B' + 1) := by
    have : Real.sqrt (Real.log d) ≤ Real.log d := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have e1 : 0 ≤ n * p / Real.sqrt d + n * Real.sqrt n / d := by positivity
  have e2 : 0 ≤ p * Real.sqrt n / Real.sqrt d + n * Real.sqrt n / d := by positivity
  have h1' : 100 * Cp * Real.log n ^ B' * Real.log d * (n * p / Real.sqrt d + n * Real.sqrt n / d) ≤
      100 * Cp * Real.log n ^ B' * Real.log d ^ (B' + 1) *
        (n * p / Real.sqrt d + n * Real.sqrt n / d) := by gcongr
  have h2' : 10 * Cp * Real.log n ^ B' * (Real.log d ^ B' * Real.sqrt (Real.log d)) *
      (p * Real.sqrt n / Real.sqrt d + n * Real.sqrt n / d) ≤
      10 * Cp * Real.log n ^ B' * Real.log d ^ (B' + 1) *
        (p * Real.sqrt n / Real.sqrt d + n * Real.sqrt n / d) := by gcongr
  have hX : 0 ≤ Cp * Real.log n ^ B' * Real.log d ^ (B' + 1) := by positivity
  have h3 : 100 * Cp * Real.log n ^ B' * Real.log d ^ (B' + 1) *
        (n * p / Real.sqrt d + n * Real.sqrt n / d) +
      10 * Cp * Real.log n ^ B' * Real.log d ^ (B' + 1) *
        (p * Real.sqrt n / Real.sqrt d + n * Real.sqrt n / d) ≤
      110 * Cp * Real.log n ^ B' * Real.log d ^ (B' + 1) *
        (n * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d) := by
    have t : 0 ≤ Cp * Real.log n ^ B' * Real.log d ^ (B' + 1) *
        (10 * (n * p / Real.sqrt d) + 100 * (p * Real.sqrt n / Real.sqrt d)) := by positivity
    nlinarith
  linarith
section Num
variable (n p d L S : ℝ) (B₀ : ℕ) (hn1 : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hd1 : 1 ≤ d)
  (hL1 : 1 ≤ L) (hS1 : 1 ≤ S)
include hn1 hp0 hp1 hd1 hL1 hS1 in
lemma X1_le (G1 : S ^ 2 * L ^ (2 * B₀) * (n ^ 2 * p) ≤ d) (G2 : S * L ^ (2 * B₀) * n ^ 2 ≤ d) :
    n * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d ≤
      3 / (S * L ^ B₀) := by
  have hd0 : 0 < d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hLB : 1 ≤ L ^ B₀ := one_le_pow₀ hL1
  have hSL : 0 < S * L ^ B₀ := by positivity
  have hsnn : Real.sqrt n ≤ n := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hL2 : L ^ (2 * B₀) = (L ^ B₀) ^ 2 := by rw [pow_mul']
  have t1 : n * p / Real.sqrt d ≤ 1 / (S * L ^ B₀) := by
    rw [div_le_div_iff₀ hsd hSL, one_mul]
    apply le_sqrt_of_sq (by positivity)
    have : (n * p * (S * L ^ B₀)) ^ 2 = S ^ 2 * L ^ (2 * B₀) * (n ^ 2 * p) * p := by
      rw [hL2]; ring
    rw [this]
    have : S ^ 2 * L ^ (2 * B₀) * (n ^ 2 * p) * p ≤ S ^ 2 * L ^ (2 * B₀) * (n ^ 2 * p) * 1 :=
      mul_le_mul_of_nonneg_left hp1 (by positivity)
    linarith
  have t2 : n * Real.sqrt n / d ≤ 1 / (S * L ^ B₀) := by
    rw [div_le_div_iff₀ hd0 hSL, one_mul]
    have a : n * Real.sqrt n ≤ n ^ 2 := by nlinarith
    have b : L ^ B₀ ≤ L ^ (2 * B₀) := pow_le_pow_right₀ hL1 (by omega)
    have := mul_le_mul a (mul_le_mul_of_nonneg_left b (by linarith : (0:ℝ) ≤ S)) (by positivity)
      (by positivity)
    nlinarith
  have t3 : p * Real.sqrt n / Real.sqrt d ≤ n * p / Real.sqrt d := by
    apply div_le_div_of_nonneg_right _ hsd.le
    nlinarith
  have : 3 / (S * L ^ B₀) = 1 / (S * L ^ B₀) + 1 / (S * L ^ B₀) + 1 / (S * L ^ B₀) := by ring
  linarith
include hn1 hp0 hp1 hd1 in
lemma X1_le2 (hnd : n ≤ d) :
    Real.sqrt d / n ^ 2 * (n * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d)
      ≤ 3 / n := by
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsd1 : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hd1
  have hsnn : Real.sqrt n ≤ n := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hdsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have e : Real.sqrt d / n ^ 2 * (n * p / Real.sqrt d + n * Real.sqrt n / d +
      p * Real.sqrt n / Real.sqrt d) = p / n + Real.sqrt n / (n * Real.sqrt d) + p * Real.sqrt n / n ^ 2 := by
    have hds : d = Real.sqrt d ^ 2 := (Real.sq_sqrt hd0.le).symm
    generalize Real.sqrt d = s at hds hsd ⊢
    rw [hds]; field_simp
  rw [e]
  have t1 : p / n ≤ 1 / n := div_le_div_of_nonneg_right hp1 hn0.le
  have t2 : Real.sqrt n / (n * Real.sqrt d) ≤ 1 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    have := Real.sqrt_le_sqrt hnd
    nlinarith
  have t3 : p * Real.sqrt n / n ^ 2 ≤ 1 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    have := mul_le_mul hp1 hsnn hsn0 (by norm_num : (0:ℝ) ≤ 1)
    nlinarith
  have : 3 / n = 1 / n + 1 / n + 1 / n := by ring
  linarith
end Num
lemma fa_num (L Ld X1 Y sdn δ Cp c₀ S n : ℝ) (B' k B₀ : ℕ) (hL1 : 1 ≤ L) (hCp : 0 ≤ Cp) (hc₀ : 0 < c₀)
    (hS1 : 1 ≤ S) (hn0 : 0 < n) (hX0 : 0 ≤ X1) (hsdn : 0 ≤ sdn)
    (hδ : δ ≤ 110 * Cp * L ^ B' * Ld ^ k * X1)
    (hLd : Ld ^ k ≤ (8 * L) ^ k + (4 * (k : ℝ)) ^ k * sdn)
    (hX1 : X1 ≤ 3 / (S * L ^ B₀)) (hX2 : sdn * X1 ≤ 3 / n)
    (hS : 660 * Cp * 8 ^ k / c₀ ≤ S) (hB : B' + k ≤ B₀)
    (hN : 660 * Cp * (4 * (k : ℝ)) ^ k / c₀ * L ^ B' ≤ n) : δ ≤ c₀ := by
  have hLB : 0 < L ^ B₀ := by positivity
  have h1 : δ ≤ 110 * Cp * L ^ B' * ((8 * L) ^ k * X1) + 110 * Cp * L ^ B' * ((4 * (k : ℝ)) ^ k * (sdn * X1)) := by
    have := mul_le_mul_of_nonneg_right hLd hX0
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 110 * Cp * L ^ B' by positivity)
    nlinarith
  have h2 : 110 * Cp * L ^ B' * ((8 * L) ^ k * X1) ≤ c₀ / 2 := by
    have a : 110 * Cp * L ^ B' * ((8 * L) ^ k * X1) ≤
        110 * Cp * L ^ B' * ((8 * L) ^ k * (3 / (S * L ^ B₀))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX1 (by positivity)) (by positivity)
    have e : 110 * Cp * L ^ B' * ((8 * L) ^ k * (3 / (S * L ^ B₀))) =
        330 * Cp * 8 ^ k / S * (L ^ (B' + k) / L ^ B₀) := by
      rw [mul_pow, pow_add]; field_simp; ring
    have b : L ^ (B' + k) / L ^ B₀ ≤ 1 := by
      rw [div_le_one hLB]; exact pow_le_pow_right₀ hL1 hB
    have c : 330 * Cp * 8 ^ k / S ≤ c₀ / 2 := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hc₀] at hS
      nlinarith
    have : 330 * Cp * 8 ^ k / S * (L ^ (B' + k) / L ^ B₀) ≤ 330 * Cp * 8 ^ k / S := by
      have : 0 ≤ 330 * Cp * 8 ^ k / S := by positivity
      nlinarith [div_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ L) (B' + k)) hLB.le]
    linarith
  have h3 : 110 * Cp * L ^ B' * ((4 * (k : ℝ)) ^ k * (sdn * X1)) ≤ c₀ / 2 := by
    have a : 110 * Cp * L ^ B' * ((4 * (k : ℝ)) ^ k * (sdn * X1)) ≤
        110 * Cp * L ^ B' * ((4 * (k : ℝ)) ^ k * (3 / n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX2 (by positivity)) (by positivity)
    have b : 110 * Cp * L ^ B' * ((4 * (k : ℝ)) ^ k * (3 / n)) ≤ c₀ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc₀] at hN
      have e : 110 * Cp * L ^ B' * ((4 * (k : ℝ)) ^ k * (3 / n)) =
          (660 * Cp * (4 * (k : ℝ)) ^ k * L ^ B') / n / 2 := by field_simp; ring
      rw [e, div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hn0]
      nlinarith
    linarith
  linarith
lemma Q_pow_le (L Q : ℝ) (hQ0 : 0 ≤ Q) (hQL : Q ≤ 4 * L) (j : ℕ) : Q ^ j ≤ 4 ^ j * L ^ j := by
  rw [← mul_pow]; exact pow_le_pow_left₀ hQ0 hQL j
lemma log4_ge : (1 : ℝ) ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith
lemma fb_num (Q L Ld K C₁ c₀ δ HV D2 n p d : ℝ) (hL1 : 1 ≤ L) (hQ0 : 0 ≤ Q) (hQL : Q ≤ 4 * L)
    (hK : 0 ≤ K) (hC : 0 ≤ C₁) (hc₀ : 0 < c₀) (hn1 : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hd0 : 0 < d) (hδ0 : 0 ≤ δ) (hδ : δ ≤ c₀)
    (hHV : 4 * HV ≤ 836 * Q ^ 6 * (K + 2) ^ 2 * L * (n ^ 2 * p / d))
    (hD0 : 0 ≤ D2) (hD : D2 ≤ 20400 * Q ^ 4 * (K + 2) ^ 2 * L * Ld ^ 2 * (n ^ 2 * p / d))
    (hLd : Ld ^ 2 ≤ (8 * L) ^ 2 + 64 * (Real.sqrt d / n ^ 2))
    (G1 : 2 * 836 * 4096 * (K + 2) ^ 2 * L ^ 7 * (n ^ 2 * p) ≤ d)
    (G2 : 4 * (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) * L ^ 7 * (n ^ 2 * p) ≤ d)
    (G3 : 16 * (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) ^ 2 * L ^ 10 * n ^ 2 ≤ d) :
    4 * HV + C₁ * δ * D2 ≤ Real.log 4 := by
  have hL0 : 0 ≤ L := by linarith
  have hn0 : 0 < n := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hY0 : 0 ≤ n ^ 2 * p / d := by positivity
  have hcD0 : 0 ≤ C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2 := by positivity
  have q6 := Q_pow_le L Q hQ0 hQL 6
  have q4 := Q_pow_le L Q hQ0 hQL 4
  have p1 : 4 * HV ≤ 1 / 2 := by
    have a : 836 * Q ^ 6 * (K + 2) ^ 2 * L * (n ^ 2 * p / d) ≤
        836 * (4 ^ 6 * L ^ 6) * (K + 2) ^ 2 * L * (n ^ 2 * p / d) := by gcongr
    have b : 836 * (4 ^ 6 * L ^ 6) * (K + 2) ^ 2 * L * (n ^ 2 * p / d) =
        (836 * 4096 * (K + 2) ^ 2 * L ^ 7 * (n ^ 2 * p)) / d := by ring
    have c : (836 * 4096 * (K + 2) ^ 2 * L ^ 7 * (n ^ 2 * p)) / d ≤ 1 / 2 := by
      rw [div_le_iff₀ hd0]; linarith
    linarith
  have hD' : D2 ≤ 20400 * 256 * 64 * (K + 2) ^ 2 *
      (L ^ 7 * (n ^ 2 * p / d) + L ^ 5 * (p / Real.sqrt d)) := by
    have a : D2 ≤ 20400 * (4 ^ 4 * L ^ 4) * (K + 2) ^ 2 * L * ((8 * L) ^ 2 + 64 * (Real.sqrt d / n ^ 2)) *
        (n ^ 2 * p / d) := by
      refine le_trans hD ?_; gcongr
    have e : 20400 * (4 ^ 4 * L ^ 4) * (K + 2) ^ 2 * L * ((8 * L) ^ 2 + 64 * (Real.sqrt d / n ^ 2)) *
        (n ^ 2 * p / d) = 20400 * 256 * 64 * (K + 2) ^ 2 *
          (L ^ 7 * (n ^ 2 * p / d) + L ^ 5 * (p / Real.sqrt d)) := by
      have hds : d = Real.sqrt d ^ 2 := (Real.sq_sqrt hd0.le).symm
      generalize Real.sqrt d = s at hds hsd ⊢
      rw [hds]; field_simp; ring
    linarith
  have p2 : C₁ * δ * D2 ≤ (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) *
      (L ^ 7 * (n ^ 2 * p / d) + L ^ 5 * (p / Real.sqrt d)) := by
    have a : C₁ * δ * D2 ≤ C₁ * c₀ * D2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hC) hD0
    have b := mul_le_mul_of_nonneg_left hD' (show 0 ≤ C₁ * c₀ by positivity)
    have e : C₁ * c₀ * (20400 * 256 * 64 * (K + 2) ^ 2 *
        (L ^ 7 * (n ^ 2 * p / d) + L ^ 5 * (p / Real.sqrt d))) =
        (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) *
          (L ^ 7 * (n ^ 2 * p / d) + L ^ 5 * (p / Real.sqrt d)) := by ring
    linarith
  generalize C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2 = cD at hcD0 G2 G3 p2
  have p3 : cD * (L ^ 7 * (n ^ 2 * p / d)) ≤ 1 / 4 := by
    have e : cD * (L ^ 7 * (n ^ 2 * p / d)) = cD * L ^ 7 * (n ^ 2 * p) / d := by ring
    rw [e, div_le_iff₀ hd0]; linarith
  have p4 : cD * (L ^ 5 * (p / Real.sqrt d)) ≤ 1 / 4 := by
    have e : cD * (L ^ 5 * (p / Real.sqrt d)) = cD * L ^ 5 * p / Real.sqrt d := by ring
    rw [e, div_le_iff₀ hsd]
    have : 4 * (cD * L ^ 5 * p) ≤ Real.sqrt d := by
      apply le_sqrt_of_sq (by positivity)
      have hpn : p ^ 2 ≤ n ^ 2 := by nlinarith
      have e2 : (4 * (cD * L ^ 5 * p)) ^ 2 = 16 * cD ^ 2 * L ^ 10 * p ^ 2 := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left hpn (show 0 ≤ 16 * cD ^ 2 * L ^ 10 by positivity)
      linarith
    linarith
  have := log4_ge
  nlinarith
lemma fc1_num (Q L Ld K Cp δ D2 X1 Y sdn Rr : ℝ) (B' k : ℕ) (hL1 : 1 ≤ L) (hQ0 : 0 ≤ Q)
    (hQL : Q ≤ 4 * L) (hK : 0 ≤ K) (hCp : 0 ≤ Cp) (hLd0 : 0 ≤ Ld) (hX0 : 0 ≤ X1) (hY0 : 0 ≤ Y)
    (hs0 : 0 ≤ sdn) (hR0 : 0 ≤ Rr)
    (hδ : δ ≤ 110 * Cp * L ^ B' * Ld ^ k * X1)
    (hD0 : 0 ≤ D2) (hD : D2 ≤ 20400 * Q ^ 4 * (K + 2) ^ 2 * L * Ld ^ 2 * Y)
    (hLd : Ld ^ (k + 2) ≤ (8 * L) ^ (k + 2) + (4 * ((k + 2 : ℕ) : ℝ)) ^ (k + 2) * sdn)
    (hY1 : X1 * Y ≤ 3 * Rr) (hY2 : X1 * Y * sdn ≤ 3 * Rr) :
    δ * D2 ≤ 6732000 * 256 * Cp * (K + 2) ^ 2 *
      (8 ^ (k + 2) + (4 * ((k + 2 : ℕ) : ℝ)) ^ (k + 2)) * L ^ (B' + k + 7) * Rr := by
  have hL0 : 0 ≤ L := by linarith
  have q4 := Q_pow_le L Q hQ0 hQL 4
  have hD' : D2 ≤ 20400 * 256 * (K + 2) ^ 2 * L ^ 5 * Ld ^ 2 * Y := by
    refine le_trans hD ?_
    have := mul_le_mul_of_nonneg_right q4
      (show 0 ≤ 20400 * (K + 2) ^ 2 * L * Ld ^ 2 * Y by positivity)
    have e1 : 20400 * Q ^ 4 * (K + 2) ^ 2 * L * Ld ^ 2 * Y =
        Q ^ 4 * (20400 * (K + 2) ^ 2 * L * Ld ^ 2 * Y) := by ring
    have e2 : 20400 * 256 * (K + 2) ^ 2 * L ^ 5 * Ld ^ 2 * Y =
        4 ^ 4 * L ^ 4 * (20400 * (K + 2) ^ 2 * L * Ld ^ 2 * Y) := by ring
    linarith
  have hδ' : δ * D2 ≤ (110 * Cp * L ^ B' * Ld ^ k * X1) *
      (20400 * 256 * (K + 2) ^ 2 * L ^ 5 * Ld ^ 2 * Y) :=
    le_trans (mul_le_mul_of_nonneg_right hδ hD0)
      (mul_le_mul_of_nonneg_left hD' (by positivity))
  have e1 : (110 * Cp * L ^ B' * Ld ^ k * X1) * (20400 * 256 * (K + 2) ^ 2 * L ^ 5 * Ld ^ 2 * Y) =
      (110 * 20400 * 256 * Cp * (K + 2) ^ 2 * L ^ (B' + 5)) * (Ld ^ (k + 2) * (X1 * Y)) := by
    rw [pow_add, pow_add]; ring
  set c4 := (4 * ((k + 2 : ℕ) : ℝ)) ^ (k + 2) with hc4
  have hc40 : 0 ≤ c4 := by positivity
  have hLk : 1 ≤ L ^ (k + 2) := one_le_pow₀ hL1
  have h2 : Ld ^ (k + 2) * (X1 * Y) ≤ (8 ^ (k + 2) + c4) * L ^ (k + 2) * (3 * Rr) := by
    have a := mul_le_mul_of_nonneg_right hLd (mul_nonneg hX0 hY0)
    rw [add_mul] at a
    have b : (8 * L) ^ (k + 2) * (X1 * Y) ≤ 8 ^ (k + 2) * L ^ (k + 2) * (3 * Rr) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hY1 (by positivity)
    have c : c4 * sdn * (X1 * Y) ≤ c4 * L ^ (k + 2) * (3 * Rr) := by
      have e : c4 * sdn * (X1 * Y) = c4 * (X1 * Y * sdn) := by ring
      rw [e]
      have h3 := mul_le_mul_of_nonneg_left hY2 hc40
      have h4 : c4 * (3 * Rr) ≤ c4 * L ^ (k + 2) * (3 * Rr) := by
        have : 0 ≤ c4 * (3 * Rr) := by positivity
        nlinarith
      linarith
    have e : (8 ^ (k + 2) + c4) * L ^ (k + 2) * (3 * Rr) =
        8 ^ (k + 2) * L ^ (k + 2) * (3 * Rr) + c4 * L ^ (k + 2) * (3 * Rr) := by ring
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 110 * 20400 * 256 * Cp * (K + 2) ^ 2 * L ^ (B' + 5) by positivity)
  have e2 : 110 * 20400 * 256 * Cp * (K + 2) ^ 2 * L ^ (B' + 5) *
      ((8 ^ (k + 2) + c4) * L ^ (k + 2) * (3 * Rr)) =
      6732000 * 256 * Cp * (K + 2) ^ 2 * (8 ^ (k + 2) + c4) * L ^ (B' + k + 7) * Rr := by
    rw [show B' + k + 7 = (B' + 5) + (k + 2) by omega, pow_add]; ring
  linarith
lemma fc2_num (Q L K C₁ s T Rr : ℝ) (B₁ : ℕ) (hL1 : 1 ≤ L) (hQ0 : 0 ≤ Q) (hQL : Q ≤ 4 * L)
    (hK : 0 ≤ K) (hC : 0 ≤ C₁) (hT0 : 0 ≤ T) (hT : T ≤ Rr)
    (hs : s ≤ 10 * Q ^ 4 * (K + 1) * (1 + C₁ * L ^ B₁) * T) :
    s ≤ 2560 * (K + 1) * (1 + C₁) * L ^ (B₁ + 4) * Rr := by
  have hL0 : 0 ≤ L := by linarith
  have q4 := Q_pow_le L Q hQ0 hQL 4
  have hLB : 1 ≤ L ^ B₁ := one_le_pow₀ hL1
  have h1 : 1 + C₁ * L ^ B₁ ≤ (1 + C₁) * L ^ B₁ := by nlinarith
  calc s ≤ 10 * Q ^ 4 * (K + 1) * (1 + C₁ * L ^ B₁) * T := hs
    _ ≤ 10 * (4 ^ 4 * L ^ 4) * (K + 1) * ((1 + C₁) * L ^ B₁) * Rr := by gcongr
    _ = 2560 * (K + 1) * (1 + C₁) * L ^ (B₁ + 4) * Rr := by rw [pow_add]; ring
lemma fc3_num (Q L Ld K κ Y sdn Rr : ℝ) (hL1 : 1 ≤ L) (hQ0 : 0 ≤ Q) (hQL : Q ≤ 4 * L)
    (hK : 0 ≤ K) (hLd0 : 0 ≤ Ld) (hY0 : 0 ≤ Y) (hs0 : 0 ≤ sdn) (hR0 : 0 ≤ Rr)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 30000 * Q ^ 2 * (K + 1) * Ld ^ 2 * Y)
    (hLd : Ld ^ 4 ≤ (8 * L) ^ 4 + 65536 * sdn) (hY1 : Y * Y ≤ Rr) (hY2 : Y * Y * sdn ≤ Rr) :
    κ ^ 2 ≤ 900000000 * 256 * 69632 * (K + 1) ^ 2 * L ^ 8 * Rr := by
  have hL0 : 0 ≤ L := by linarith
  have q2 := Q_pow_le L Q hQ0 hQL 2
  have h1 : κ ≤ 480000 * (K + 1) * L ^ 2 * Ld ^ 2 * Y := by
    refine le_trans hκ ?_
    have := mul_le_mul_of_nonneg_right q2 (show 0 ≤ 30000 * (K + 1) * Ld ^ 2 * Y by positivity)
    have e1 : 30000 * Q ^ 2 * (K + 1) * Ld ^ 2 * Y = Q ^ 2 * (30000 * (K + 1) * Ld ^ 2 * Y) := by
      ring
    have e2 : 480000 * (K + 1) * L ^ 2 * Ld ^ 2 * Y =
        4 ^ 2 * L ^ 2 * (30000 * (K + 1) * Ld ^ 2 * Y) := by ring
    linarith
  have h2 : κ ^ 2 ≤ (480000 * (K + 1) * L ^ 2 * Ld ^ 2 * Y) ^ 2 := pow_le_pow_left₀ hκ0 h1 2
  have e : (480000 * (K + 1) * L ^ 2 * Ld ^ 2 * Y) ^ 2 =
      480000 ^ 2 * (K + 1) ^ 2 * L ^ 4 * (Ld ^ 4 * (Y * Y)) := by ring
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have h3 : Ld ^ 4 * (Y * Y) ≤ 69632 * L ^ 4 * Rr := by
    have a := mul_le_mul_of_nonneg_right hLd (mul_nonneg hY0 hY0)
    rw [add_mul, mul_pow] at a
    have b := mul_le_mul_of_nonneg_left hY1 (show (0 : ℝ) ≤ 8 ^ 4 * L ^ 4 by positivity)
    have c : 65536 * sdn * (Y * Y) ≤ 65536 * Rr := by nlinarith
    have c2 : 65536 * Rr ≤ 65536 * L ^ 4 * Rr := by nlinarith
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 480000 ^ 2 * (K + 1) ^ 2 * L ^ 4 by positivity)
  have e2 : 480000 ^ 2 * (K + 1) ^ 2 * L ^ 4 * (69632 * L ^ 4 * Rr) =
      900000000 * 256 * 69632 * (K + 1) ^ 2 * L ^ 8 * Rr := by ring
  linarith
lemma comb_num (C₁ x y z A1 A2 A3 L R T : ℝ) (a1 a2 a3 B : ℕ) (hC : 0 ≤ C₁) (hL1 : 1 ≤ L)
    (hR : 0 ≤ R) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hx : x ≤ A1 * L ^ a1 * R) (hy : y ≤ A2 * L ^ a2 * R) (hz : z ≤ A3 * L ^ a3 * R)
    (h1 : a1 ≤ B) (h2 : a2 ≤ B) (h3 : a3 ≤ B) (hT : C₁ * (A1 + A2 + A3) ≤ T) :
    C₁ * (x + y + z) ≤ T * L ^ B * R := by
  have l1 : L ^ a1 ≤ L ^ B := pow_le_pow_right₀ hL1 h1
  have l2 : L ^ a2 ≤ L ^ B := pow_le_pow_right₀ hL1 h2
  have l3 : L ^ a3 ≤ L ^ B := pow_le_pow_right₀ hL1 h3
  have hLB : 0 ≤ L ^ B := by positivity
  have hx' : x ≤ A1 * L ^ B * R := le_trans hx (by gcongr)
  have hy' : y ≤ A2 * L ^ B * R := le_trans hy (by gcongr)
  have hz' : z ≤ A3 * L ^ B * R := le_trans hz (by gcongr)
  have s : x + y + z ≤ (A1 + A2 + A3) * (L ^ B * R) := by nlinarith
  have s2 := mul_le_mul_of_nonneg_left s hC
  have s3 := mul_le_mul_of_nonneg_right hT (show 0 ≤ L ^ B * R by positivity)
  nlinarith
lemma fin_Y3 (n p d : ℝ) (hn1 : 1 ≤ n) (hp0 : 0 < p) (hd1 : 1 ≤ d) :
    n ^ 2 * p / d * (n ^ 2 * p / d) ≤ Rr n p d ∧
      n ^ 2 * p / d * (n ^ 2 * p / d) * (Real.sqrt d / n ^ 2) ≤ Rr n p d := by
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hdsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have r1 : 0 ≤ n * Real.sqrt n * Real.sqrt p / d := by positivity
  have r2 : 0 ≤ (n ^ 3 * p ^ 2 + n ^ 2 * Real.sqrt n) / (d * Real.sqrt d) := by positivity
  constructor
  · have e : n ^ 2 * p / d * (n ^ 2 * p / d) = n ^ 4 * p ^ 2 / d ^ 2 := by ring
    rw [e]; unfold Rr; linarith
  · have e : n ^ 2 * p / d * (n ^ 2 * p / d) * (Real.sqrt d / n ^ 2) =
        n ^ 2 * p ^ 2 / (d * Real.sqrt d) := by
      have hds : d = Real.sqrt d ^ 2 := (Real.sq_sqrt hd0.le).symm
      generalize Real.sqrt d = s at hds hsd ⊢
      rw [hds]; field_simp
    rw [e]
    have : n ^ 2 * p ^ 2 / (d * Real.sqrt d) ≤ (n ^ 3 * p ^ 2 + n ^ 2 * Real.sqrt n) / (d * Real.sqrt d) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : n ^ 2 * p ^ 2 ≤ n ^ 3 * p ^ 2 := by
        have := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ n ^ 2 * p ^ 2 by positivity)
        nlinarith
      nlinarith [mul_nonneg (sq_nonneg n) hsn0]
    unfold Rr
    have : 0 ≤ n ^ 4 * p ^ 2 / d ^ 2 := by positivity
    linarith
lemma f3_core (K C₁ : ℝ) (B₁ : ℕ) (c₀ C' : ℝ) (B' : ℕ) (hK : 0 < K) (hC : 0 < C₁) (hc₀ : 0 < c₀)
    (Cp S : ℝ) (B₀ : ℕ) (hCp : C' ≤ Cp) (hCp0 : 0 ≤ Cp) (hS1 : 1 ≤ S)
    (hB₀ : 4 * B₁ + B' + (B' + 1) + 20 ≤ B₀)
    (s1 : 6400 ≤ S) (s2 : 518400 ≤ S)
    (s3 : 12 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ≤ S)
    (s4 : 144 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 ≤ S)
    (s5 : 4 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 ≤ S)
    (s6 : 72000 ^ 2 * 65536 * (K + 2) ^ 2 ≤ S)
    (s7 : 2 * 836 * 4096 * (K + 2) ^ 2 ≤ S)
    (s8 : 4 * (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) ≤ S)
    (s9 : 16 * (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) ^ 2 ≤ S)
    (s10 : 660 * Cp * 8 ^ (B' + 1) / c₀ ≤ S)
    (s11 : C₁ * (6732000 * 256 * Cp * (K + 2) ^ 2 *
        (8 ^ (B' + 1 + 2) + (4 * ((B' + 1 + 2 : ℕ) : ℝ)) ^ (B' + 1 + 2)) +
        2560 * (K + 1) * (1 + C₁) + 900000000 * 256 * 69632 * (K + 1) ^ 2) ≤ S ^ 2)
    (n : ℕ) (hn : 3 ≤ n)
    (hN1 : 2 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) ≤ n)
    (hN2 : 660 * Cp * (4 * ((B' + 1 : ℕ) : ℝ)) ^ (B' + 1) / c₀ * Real.log n ^ B' ≤ n)
    (p : ℝ) (d : ℕ) (hR : RbtRange (S ^ 2) (2 * B₀) n p d)
    (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f)
    (R Aa : ℝ) (hR0 : 0 ≤ R) (hA0 : 0 ≤ Aa) (hRb : R ≤ C' * Real.log n ^ B' * rbtR0 n p d)
    (hAb : Aa ≤ C' * Real.log n ^ B' * Real.log d ^ B' * rbtA0 n p d) :
    rbtB d ^ 2 * R + rbtB d * Aa ≤ c₀ ∧
    4 * qfHalfVar (rbtM p d H v W) m e +
        C₁ * (rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) ≤ Real.log 4 ∧
    C₁ * ((rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) +
        Real.sqrt (qfVarY (rbtKap p d H v W) e f) +
        (rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j) ^ 2) ≤
      S ^ 2 * Real.log n ^ (2 * B₀) * Rerr n d p := by
  have hS2 : S ≤ S ^ 2 := by nlinarith
  obtain ⟨hp0, hp1, hnp, hpsn, DA, DB, -, hd3⟩ := d_facts S hS1 (2 * B₀) n p d hn hR
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hp1' : p ≤ 1 := by linarith
  obtain ⟨hHV, hD0, hD2, hVY, hκ0, hκ⟩ := rbg_f3est K C₁ B₁ n p d hK.le hC.le hn hd3 hp0 hp1 hnp hpsn
      (DB _ _ s1 (by omega)) (DA _ _ (le_trans s2 hS2) (by omega)) (DB _ _ s3 (by omega))
      (DB _ _ s4 (by omega)) (DB _ _ s5 (by omega)) (DB _ _ s6 (by omega)) hN1 H v W m e f hyp
  have hδ := delta1_le n d p hn hd3 hp0 C' Cp hCp hCp0 B' R Aa hR0 hA0 hRb hAb
  have hδ0 : 0 ≤ rbtB d ^ 2 * R + rbtB d * Aa := by have := rbtB_nonneg d; positivity
  have hQ0 : (0 : ℝ) ≤ Real.log n + 3 := by linarith
  have hQL : Real.log n + 3 ≤ 4 * Real.log n := by linarith
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
  have hsdn : 0 ≤ Real.sqrt (d : ℝ) / (n : ℝ) ^ 2 := by positivity
  have hLd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hnd : (n : ℝ) ≤ d := by
    have h := DB 1 0 hS1 (by omega)
    rw [pow_zero, one_mul, one_mul] at h
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
    linarith
  have G1 := DA (S ^ 2) (2 * B₀) le_rfl le_rfl
  have G2 := DB S (2 * B₀) le_rfl le_rfl
  have hX0 : 0 ≤ (n : ℝ) * p / Real.sqrt d + n * Real.sqrt n / d + p * Real.sqrt n / Real.sqrt d := by
    positivity
  have hX1 := X1_le n p d (Real.log n) S B₀ hn1 hp0 hp1' hd1 hL1 hS1 G1 G2
  have hX2 := X1_le2 n p d hn1 hp0 hp1' hd1 hnd
  have hLdk := logd_le (B' + 1) n d hn1 hd1
  rw [mul_div_assoc] at hLdk
  have ha := fa_num (Real.log n) (Real.log d) _ 0 _ _ Cp c₀ S n B' (B' + 1) B₀ hL1 hCp0 hc₀ hS1 hn0
    hX0 hsdn hδ hLdk hX1 hX2 s10 (by omega) hN2
  refine ⟨ha, ?_, ?_⟩
  · have hL2 := logd_le 2 n d hn1 hd1
    have e2 : (4 * ((2 : ℕ) : ℝ)) ^ 2 * Real.sqrt d / (n : ℝ) ^ 2 =
        64 * (Real.sqrt d / (n : ℝ) ^ 2) := by push_cast; ring
    rw [e2] at hL2
    exact fb_num _ (Real.log n) (Real.log d) K C₁ c₀ _ _ _ n p d hL1 hQ0 hQL hK.le hC.le hc₀ hn1 hp0
      hp1' hd0 hδ0 ha hHV hD0 hD2 hL2 (DA _ _ (le_trans s7 hS2) (by omega))
      (DA _ _ (le_trans s8 hS2) (by omega)) (DB _ _ s9 (by omega))
  · have hRr : Rerr n d p = Rr n p d := by rw [Rerr_eq n d p hp0.le]; rfl
    rw [hRr]
    obtain ⟨r1, r2, r3⟩ := Rr_parts n p d hn1 hp0 hp1' hd1 hpsn
    have hR0' : 0 ≤ Rr n p d := by unfold Rr; linarith
    have hY0 : 0 ≤ (n : ℝ) ^ 2 * p / d := by positivity
    have hY1 := fin_Y1 n p d hn1 hp0 hp1' hd1 hpsn
    have hY2 := fin_Y2 n p d hn1 hp0 hp1' hd1 hpsn
    obtain ⟨hY3, hY4⟩ := fin_Y3 n p d hn1 hp0 hd1
    have hLk := logd_le (B' + 1 + 2) n d hn1 hd1
    rw [mul_div_assoc] at hLk
    have h1 := fc1_num _ (Real.log n) (Real.log d) K Cp _ _ _ _ _ _ B' (B' + 1) hL1 hQ0 hQL hK.le hCp0
      hLd0 hX0 hY0 hsdn hR0' hδ hD0 hD2 hLk hY1 hY2
    have hT : (n : ℝ) * Real.sqrt n * Real.sqrt p / d ≤ Rr n p d := by unfold Rr; linarith
    have h2 := fc2_num _ (Real.log n) K C₁ _ _ _ B₁ hL1 hQ0 hQL hK.le hC.le r1 hT hVY
    have hL4 := logd_le 4 n d hn1 hd1
    have e4 : (4 * ((4 : ℕ) : ℝ)) ^ 4 * Real.sqrt d / (n : ℝ) ^ 2 =
        65536 * (Real.sqrt d / (n : ℝ) ^ 2) := by push_cast; ring
    rw [e4] at hL4
    have h3 := fc3_num _ (Real.log n) (Real.log d) K _ _ _ _ hL1 hQ0 hQL hK.le hLd0 hY0 hsdn hR0'
      hκ0 hκ hL4 hY3 hY4
    exact comb_num C₁ _ _ _ _ _ _ (Real.log n) _ _ _ _ _ _ hC.le hL1 hR0' (by positivity)
      (by positivity) (by positivity) h1 h2 h3 (by omega) (by omega) (by omega) s11
theorem f3_main : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ, ∀ c₀ : ℝ, 0 < c₀ →
    ∀ (C' : ℝ) (B' : ℕ),
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    ∀ R Aa : ℝ, 0 ≤ R → 0 ≤ Aa → R ≤ C' * Real.log n ^ B' * rbtR0 n p d →
    Aa ≤ C' * Real.log n ^ B' * Real.log d ^ B' * rbtA0 n p d →
    rbtB d ^ 2 * R + rbtB d * Aa ≤ c₀ ∧
    4 * qfHalfVar (rbtM p d H v W) m e +
        C₁ * (rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) ≤ Real.log 4 ∧
    C₁ * ((rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) +
        Real.sqrt (qfVarY (rbtKap p d H v W) e f) +
        (rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j) ^ 2) ≤
      C * Real.log n ^ B * Rerr n d p := by
  intro K hK C₁ hC B₁ c₀ hc₀ C' B'
  obtain ⟨N1, hN1⟩ := eventually_logpow_le (2 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁))) (2 * B₁)
  obtain ⟨N2, hN2⟩ := eventually_logpow_le
    (660 * (|C'| + 1) * (4 * ((B' + 1 : ℕ) : ℝ)) ^ (B' + 1) / c₀) B'
  have hCp0 : (0 : ℝ) ≤ |C'| + 1 := by positivity
  have t1 : (0 : ℝ) ≤ 12 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) := by positivity
  have t2 : (0 : ℝ) ≤ 144 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 := by positivity
  have t3 : (0 : ℝ) ≤ 4 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 := by positivity
  have t4 : (0 : ℝ) ≤ 72000 ^ 2 * 65536 * (K + 2) ^ 2 := by positivity
  have t5 : (0 : ℝ) ≤ 2 * 836 * 4096 * (K + 2) ^ 2 := by positivity
  have t6 : (0 : ℝ) ≤ 4 * (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) := by positivity
  have t7 : (0 : ℝ) ≤ 16 * (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) ^ 2 := by positivity
  have t8 : (0 : ℝ) ≤ 660 * (|C'| + 1) * 8 ^ (B' + 1) / c₀ := by positivity
  have t9 : (0 : ℝ) ≤ C₁ * (6732000 * 256 * (|C'| + 1) * (K + 2) ^ 2 *
        (8 ^ (B' + 1 + 2) + (4 * ((B' + 1 + 2 : ℕ) : ℝ)) ^ (B' + 1 + 2)) +
        2560 * (K + 1) * (1 + C₁) + 900000000 * 256 * 69632 * (K + 1) ^ 2) := by positivity
  generalize hS : 1 + 6400 + 518400 + 12 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) +
    144 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 + 4 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 +
    72000 ^ 2 * 65536 * (K + 2) ^ 2 + 2 * 836 * 4096 * (K + 2) ^ 2 +
    4 * (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) +
    16 * (C₁ * c₀ * 20400 * 256 * 64 * (K + 2) ^ 2) ^ 2 + 660 * (|C'| + 1) * 8 ^ (B' + 1) / c₀ +
    C₁ * (6732000 * 256 * (|C'| + 1) * (K + 2) ^ 2 *
        (8 ^ (B' + 1 + 2) + (4 * ((B' + 1 + 2 : ℕ) : ℝ)) ^ (B' + 1 + 2)) +
        2560 * (K + 1) * (1 + C₁) + 900000000 * 256 * 69632 * (K + 1) ^ 2) = S
  have hS1 : 1 ≤ S := by linarith
  have hS2 : S ≤ S ^ 2 := by nlinarith
  refine ⟨S ^ 2, 2 * (4 * B₁ + B' + (B' + 1) + 20), max (max N1 N2) 3, by positivity, ?_⟩
  intro n hn p d hR H v W m e f hyp R Aa hR0 hA0 hRb hAb
  exact f3_core K C₁ B₁ c₀ C' B' hK hC hc₀ (|C'| + 1) S _ (le_abs_self C' |>.trans (by linarith))
    hCp0 hS1 le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    n (by omega) (hN1 n (by omega)) (hN2 n (by omega)) p d hR H v W m e f hyp R Aa hR0 hA0 hRb hAb

end RBGM

open RGGThreshold in
theorem solution : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ, ∀ c₀ : ℝ, 0 < c₀ →
    ∀ (C' : ℝ) (B' : ℕ),
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    ∀ R Aa : ℝ, 0 ≤ R → 0 ≤ Aa → R ≤ C' * Real.log n ^ B' * rbtR0 n p d →
    Aa ≤ C' * Real.log n ^ B' * Real.log d ^ B' * rbtA0 n p d →
    rbtB d ^ 2 * R + rbtB d * Aa ≤ c₀ ∧
    4 * qfHalfVar (rbtM p d H v W) m e +
        C₁ * (rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) ≤ Real.log 4 ∧
    C₁ * ((rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) +
        Real.sqrt (qfVarY (rbtKap p d H v W) e f) +
        (rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j) ^ 2) ≤
      C * Real.log n ^ B * Rerr n d p :=
  RBGM.f3_main
