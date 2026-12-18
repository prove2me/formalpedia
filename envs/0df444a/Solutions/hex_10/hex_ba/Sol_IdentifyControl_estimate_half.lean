-- Prove2me | solution 1 for IdentifyControl.estimate_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:43:11.685735+00:00
-- url     : https://prove2.me/submissions/78c1f250-594c-4f3d-b38a-7d6392ed3ec0

import Mathlib
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

/-! # The final estimate of the proof of Theorem 6.2 (corrected range) -/

namespace IdentifyControl
open SCX

lemma kk_log_bound {n : ℕ} (hn : 2 ≤ n) : (kk n : ℝ) * Real.log 2 < Real.log n + Real.log 2 := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < n)
  have hk : 1 ≤ kk n := by
    unfold kk
    exact Nat.clog_pos (by norm_num) (by omega)
  have h' : ((2 : ℝ) ^ (kk n - 1)) < n := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow] at hl
  have : ((kk n - 1 : ℕ) : ℝ) = (kk n : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  rw [this] at hl
  linarith

end IdentifyControl
namespace IdentifyControl
open SCX

lemma poly_le_two_pow (k : ℕ) (hk : 10 ≤ k) : 100 * (k * (2 * k + 1)) ≤ 29 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

lemma kk_ge_ten {n : ℕ} (hn : 1024 ≤ n) : 10 ≤ kk n := by
  by_contra h
  push_neg at h
  have h1 : n ≤ 2 ^ kk n := Nat.le_pow_clog (by norm_num) n
  have h2 : 2 ^ kk n ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `ln(ℓ (n+1)) · k/ℓ ≤ 0.29` for `n ≥ 1024` -/
lemma small_term {n : ℕ} (hn : 1024 ≤ n) :
    Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n) ≤ 29 / 100 := by
  have hk := kk_ge_ten hn
  have hl0 : (0 : ℝ) < ll n := by unfold ll; positivity
  have hnl : (n : ℝ) ≤ ll n := by unfold ll; exact_mod_cast Nat.le_pow_clog (by norm_num) n
  -- `ℓ (n+1) ≤ 2^(2k+1)`
  have hX : Real.log ((ll n : ℝ) * (n + 1)) ≤ 2 * kk n + 1 := by
    have h1 : (ll n : ℝ) * (n + 1) ≤ 2 ^ (2 * kk n + 1) := by
      have : (ll n : ℝ) * (n + 1) ≤ (ll n : ℝ) * (2 * ll n) := by
        apply mul_le_mul_of_nonneg_left _ hl0.le
        have : (1 : ℝ) ≤ ll n := by unfold ll; exact_mod_cast Nat.one_le_two_pow
        linarith
      refine this.trans (le_of_eq ?_)
      unfold ll; push_cast; ring
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    push_cast at h2
    have hk0 : (0 : ℝ) ≤ 2 * kk n + 1 := by positivity
    nlinarith
  have hX0 : 0 ≤ Real.log ((ll n : ℝ) * (n + 1)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ll n := by unfold ll; exact_mod_cast Nat.one_le_two_pow
    nlinarith
  have hpow := poly_le_two_pow (kk n) hk
  have hpow' : (100 : ℝ) * (kk n * (2 * kk n + 1)) ≤ 29 * ll n := by
    unfold ll; exact_mod_cast hpow
  calc Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n)
      ≤ (2 * kk n + 1) * ((kk n : ℝ) / ll n) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
    _ = (kk n * (2 * kk n + 1)) / ll n := by ring
    _ ≤ 29 / 100 := by rw [div_le_div_iff₀ hl0 (by norm_num)]; linarith

/-- **Sharper final estimate.** For every `δ > 0` there is `N` such that for all `n ≥ N` and
`m ≥ 1`, `ln(ℓ (n+1)) (k/ℓ + m) ≤ (2 + δ) m ln n`. -/
theorem estimate_half_main (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 1 ≤ m →
      Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + m) ≤ (2 + δ) * Real.log n * m := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.exp (1 / δ))
  refine ⟨max 1024 N0, fun n m hn hm => ?_⟩
  have hn1 : 1024 ≤ n := le_of_max_le_left hn
  have hn2 : N0 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set L := Real.log (n : ℝ)
  -- `L ≥ 1/δ`
  have hL : 1 / δ ≤ L := by
    rw [Real.le_log_iff_exp_le hn0]
    exact (hN0.trans_le (by exact_mod_cast hn2)).le
  have hLδ : 1 ≤ δ * L := by
    have := mul_le_mul_of_nonneg_left hL hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at this
  -- `ln(ℓ(n+1)) ≤ 2 L + 0.71`
  have hk := kk_log_bound (by omega : 2 ≤ n)
  have l2b := Real.log_two_lt_d9
  have hn1' : Real.log ((n : ℝ) + 1) ≤ L + 1 / 1024 := by
    have h1 : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at h1
    have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    have h3 : (1 : ℝ) / n ≤ 1 / 1024 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hn1
    linarith
  have hl0 : (0 : ℝ) < ll n := by unfold ll; positivity
  have hlogl : Real.log (ll n : ℝ) = kk n * Real.log 2 := by
    unfold ll; push_cast; rw [Real.log_pow]
  have hX : Real.log ((ll n : ℝ) * (n + 1)) ≤ 2 * L + 0.71 := by
    rw [Real.log_mul hl0.ne' (by positivity), hlogl]
    linarith
  have hsmall := small_term hn1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hX0 : 0 ≤ Real.log ((ll n : ℝ) * (n + 1)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ll n := by unfold ll; exact_mod_cast Nat.one_le_two_pow
    nlinarith
  calc Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + m)
      = Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n) +
          Real.log ((ll n : ℝ) * (n + 1)) * m := by ring
    _ ≤ 29 / 100 + (2 * L + 0.71) * m := by
        gcongr
    _ ≤ (2 + δ) * L * m := by nlinarith

end IdentifyControl

open IdentifyControl SCX

theorem solution (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 1 ≤ m →
      Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + m) ≤ (2 + δ) * Real.log n * m :=
  IdentifyControl.estimate_half_main δ hδ
