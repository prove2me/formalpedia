-- Prove2me | solution 1 for KedlayaUmans.Multimodular.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T14:47:43.132923+00:00
-- url     : https://prove2.me/submissions/42926075-5d0f-4701-bbe3-a97f6bdbc788

import Mathlib
import Definitions.hex_14.hex_1e.Def_KedlayaUmans_Multimodular_Algorithm

namespace KUSol
open Real Chebyshev

lemma prod11 : 3^6 ≤ ∏ p ∈ Nat.primesLE 11, p := by decide
lemma prod88 : 3^45 ≤ ∏ p ∈ Nat.primesLE 88, p := by decide

lemma prod_mono {a n : ℕ} (h : a ≤ n) :
    ∏ p ∈ Nat.primesLE a, p ≤ ∏ p ∈ Nat.primesLE n, p := by
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨le_trans hp.1 h, hp.2⟩
  · intro _ hp _
    exact (Nat.prime_of_mem_primesLE hp).one_lt.le

lemma prod_pos (n : ℕ) : 0 < ∏ p ∈ Nat.primesLE n, p :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesLE hp).pos

lemma log_prod (n : ℕ) : Real.log ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) = θ n := by
  rw [theta_eq_sum_primesLE_log, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma log_pow3_le {k a : ℕ} (h : 3 ^ k ≤ ∏ p ∈ Nat.primesLE a, p) {n : ℕ} (han : a ≤ n) :
    (k : ℝ) ≤ θ n := by
  rw [← log_prod]
  have h1 : ((3 ^ k : ℕ) : ℝ) ≤ ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) := by
    exact_mod_cast le_trans h (prod_mono han)
  have h2 : Real.log ((3 ^ k : ℕ) : ℝ) ≤ Real.log ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) h1
  have h3 : Real.log ((3 ^ k : ℕ) : ℝ) = k * Real.log 3 := by
    push_cast; rw [Real.log_pow]
  have := one_lt_log_three
  have hk : (0 : ℝ) ≤ k := by positivity
  nlinarith

/-- `log u ≤ u / e` for `u > 0`. -/
lemma log_le_div_e {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < u / Real.exp 1 by positivity)
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma analytic {n : ℕ} (hn : 704 ≤ n) : ((n : ℝ) + 1) / 16 ≤ θ n := by
  have hθ := theta_ge n
  have hnR : (704 : ℝ) ≤ n := by exact_mod_cast hn
  set s : ℝ := √(n : ℝ) with hs
  set u : ℝ := √s with hu
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hss : s * s = n := Real.mul_self_sqrt (by positivity)
  have huu : u * u = s := Real.mul_self_sqrt hs0
  have hs_ge : (26.5 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu_ge : (5.14 : ℝ) ≤ u := by
    rw [hu, Real.le_sqrt (by norm_num) hs0]; linarith
  have hupos : 0 < u := by linarith
  -- log n = 4 log u
  have hlogn : Real.log n = 4 * Real.log u := by
    have : (n : ℝ) = u ^ 4 := by rw [← hss, ← huu]; ring
    rw [this, Real.log_pow]; norm_num
  have hlu := log_le_div_e hupos
  have he := Real.exp_one_gt_d9
  have hlu' : Real.log u ≤ u / 2.7182818 := by
    calc Real.log u ≤ u / Real.exp 1 := hlu
      _ ≤ u / 2.7182818 := by
        apply div_le_div_of_nonneg_left hu0 (by norm_num) (by linarith)
  have hdiv : u / 2.7182818 ≤ 0.3679 * u := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hL : Real.log n ≤ 1.4716 * u := by
    rw [hlogn]; linarith
  -- log (n+1) ≤ log 2 + log n
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hn4 : (n : ℝ) = u ^ 4 := by rw [← hss, ← huu]; ring
  have hs2 : s = u * u := huu.symm
  have key : 2 * s * Real.log n ≤ 2 * (u * u) * (1.4716 * u) := by
    rw [hs2]; apply mul_le_mul_of_nonneg_left hL; positivity
  have key2 : (u ^ 4 + 1) / 16 ≤
      u ^ 4 * Real.log 2 - (Real.log 2 + 1.4716 * u) - 2 * (u * u) * (1.4716 * u) := by
    have h5 : 0 ≤ u - 5.14 := by linarith
    nlinarith [mul_nonneg h5 h5, mul_nonneg (mul_nonneg h5 h5) h5,
      mul_nonneg (mul_nonneg h5 h5) (mul_nonneg h5 h5), mul_nonneg h5 hu0,
      mul_nonneg (mul_nonneg h5 hu0) hu0, mul_nonneg (mul_nonneg (mul_nonneg h5 hu0) hu0) hu0]
  have hnl : (n : ℝ) * Real.log 2 = u ^ 4 * Real.log 2 := by rw [hn4]
  rw [show ((n : ℝ) + 1) / 16 = (u ^ 4 + 1) / 16 by rw [hn4]]
  linarith

lemma theta_bound {n : ℕ} (hn : 11 ≤ n) : ((n : ℝ) + 1) / 16 ≤ θ n := by
  rcases lt_or_ge n 88 with h1 | h1
  · have := log_pow3_le prod11 hn
    have : (n : ℝ) ≤ 87 := by exact_mod_cast (by omega : n ≤ 87)
    push_cast at *; linarith
  rcases lt_or_ge n 704 with h2 | h2
  · have := log_pow3_le prod88 h1
    have : (n : ℝ) ≤ 703 := by exact_mod_cast (by omega : n ≤ 703)
    push_cast at *; linarith
  · exact analytic h2

end KUSol

open KedlayaUmans.Multimodular in
theorem solution (N : ℕ) (hN : 2 ≤ N) :
    N < ∏ p ∈ primesUpTo (16 * Real.log (N : ℝ)), p := by
  unfold primesUpTo
  set n := ⌊16 * Real.log (N : ℝ)⌋₊ with hn
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hl2 := Real.log_two_gt_d9
  have h11 : 11 ≤ n := by
    rw [hn]; apply Nat.le_floor; push_cast; linarith
  have hlt : 16 * Real.log N < n + 1 := Nat.lt_floor_add_one _
  have hθ := KUSol.theta_bound h11
  rw [← KUSol.log_prod] at hθ
  have hlog : Real.log N < Real.log ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) := by linarith
  have hpos : (0 : ℝ) < N := by linarith
  have := (Real.log_lt_log_iff hpos (by exact_mod_cast KUSol.prod_pos n)).1 hlog
  exact_mod_cast this
