-- Prove2me | solution 1 for BeatingGV42.sec_4_5_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:26:39.154998+00:00
-- url     : https://prove2.me/submissions/aaa30975-9322-4be2-8357-23b481ee9709

import Mathlib
import Definitions.hex_50.hex_3c.Def_BeatingGV42_Fgap
import Definitions.hex_79.hex_15.Def_BeatingGV42_aGV

section
set_option autoImplicit false

namespace BeatingGV42.Dev.A

lemma ser (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    |(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + Real.log (1 - x)| ≤ x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx]; exact hx1) n
  rwa [abs_of_nonneg hx] at h

lemma log_eq_9_8 : Real.log (8 / 9) = 3 * Real.log 2 - 2 * Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_4_5 : Real.log (4 / 5) = 2 * Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

lemma log_eq_49_50 : Real.log (49 / 50) = 2 * Real.log 7 - Real.log 2 - 2 * Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num,
    show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_39_40 : Real.log (39 / 40) =
    Real.log 3 + Real.log 13 - 3 * Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (39 : ℝ) = 3 * 13 by norm_num,
    show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring

lemma log_eq_40_41 : Real.log (40 / 41) = 3 * Real.log 2 + Real.log 5 - Real.log 41 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (40 : ℝ) = 2 ^ 3 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring

lemma log_eq_60_61 : Real.log (60 / 61) =
    2 * Real.log 2 + Real.log 3 + Real.log 5 - Real.log 61 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]; push_cast; ring

lemma prime_logs :
    |Real.log 2 - 0.6931471806| ≤ 1 / 10 ^ 8 ∧ |Real.log 3 - 1.0986122887| ≤ 1 / 10 ^ 8 ∧
    |Real.log 5 - 1.6094379124| ≤ 1 / 10 ^ 8 ∧ |Real.log 7 - 1.9459101491| ≤ 1 / 10 ^ 8 ∧
    |Real.log 13 - 2.5649493575| ≤ 1 / 10 ^ 8 ∧ |Real.log 41 - 3.7135720667| ≤ 1 / 10 ^ 8 ∧
    |Real.log 61 - 4.1108738642| ≤ 1 / 10 ^ 8 := by
  have h2 : |Real.log 2 - 287209 / 414355| ≤ 1 / 10 ^ 10 := Real.log_two_near_10
  have s9 := ser (1 / 9) (by norm_num) (by norm_num) 9
  have s5 := ser (1 / 5) (by norm_num) (by norm_num) 12
  have s50 := ser (1 / 50) (by norm_num) (by norm_num) 5
  have s40 := ser (1 / 40) (by norm_num) (by norm_num) 5
  have s41 := ser (1 / 41) (by norm_num) (by norm_num) 5
  have s61 := ser (1 / 61) (by norm_num) (by norm_num) 5
  rw [show (1 : ℝ) - 1 / 9 = 8 / 9 by norm_num, log_eq_9_8] at s9
  rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, log_eq_4_5] at s5
  rw [show (1 : ℝ) - 1 / 50 = 49 / 50 by norm_num, log_eq_49_50] at s50
  rw [show (1 : ℝ) - 1 / 40 = 39 / 40 by norm_num, log_eq_39_40] at s40
  rw [show (1 : ℝ) - 1 / 41 = 40 / 41 by norm_num, log_eq_40_41] at s41
  rw [show (1 : ℝ) - 1 / 61 = 60 / 61 by norm_num, log_eq_60_61] at s61
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s9 s5 s50 s40 s41 s61
  rw [abs_le] at h2 s9 s5 s50 s40 s41 s61
  norm_num at h2 s9 s5 s50 s40 s41 s61
  simp only [abs_le]
  repeat' apply And.intro
  all_goals linarith [h2.1, h2.2, s9.1, s9.2, s5.1, s5.2, s50.1, s50.2, s40.1, s40.2, s41.1, s41.2, s61.1, s61.2]

lemma log_eq_39_100 : Real.log (39 / 100) =
    Real.log 3 + Real.log 13 - 2 * Real.log 2 - 2 * Real.log 5 := by
  rw [show (39 / 100 : ℝ) = (3 * 13) / (2 ^ 2 * 5 ^ 2) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_61_100 : Real.log (61 / 100) =
    Real.log 61 - 2 * Real.log 2 - 2 * Real.log 5 := by
  rw [show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_12_25 : Real.log (12 / 25) =
    2 * Real.log 2 + Real.log 3 - 2 * Real.log 5 := by
  rw [show (12 / 25 : ℝ) = (2 ^ 2 * 3) / 5 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; push_cast; ring

lemma log_eq_13_25 : Real.log (13 / 25) = Real.log 13 - 2 * Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

lemma log_49 : Real.log 49 = 2 * Real.log 7 := by
  rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

lemma F_left : (5 : ℝ) / 10 ^ 5 ≤ Fgap (39 / 100) := by
  obtain ⟨b2, b3, b5, b7, b13, b41, b61⟩ := prime_logs
  rw [abs_le] at b2 b3 b5 b7 b13 b41 b61
  unfold Fgap Real.binEntropy
  rw [show (1 : ℝ) - 39 / 100 = 61 / 100 by norm_num, Real.log_inv, Real.log_inv,
    log_eq_39_100, log_eq_61_100, log_49]
  norm_num at *
  linarith [b2.1, b2.2, b3.1, b3.2, b5.1, b5.2, b7.1, b7.2, b13.1, b13.2, b41.1, b41.2, b61.1, b61.2]

lemma F_right : (5 : ℝ) / 10 ^ 5 ≤ Fgap (48 / 100) := by
  obtain ⟨b2, b3, b5, b7, b13, b41, b61⟩ := prime_logs
  rw [abs_le] at b2 b3 b5 b7 b13 b41 b61
  unfold Fgap Real.binEntropy
  rw [show (1 : ℝ) - 48 / 100 = 13 / 25 by norm_num, show (48 / 100 : ℝ) = 12 / 25 by norm_num,
    Real.log_inv, Real.log_inv, log_eq_12_25, log_eq_13_25, log_49]
  norm_num at *
  linarith [b2.1, b2.2, b3.1, b3.2, b5.1, b5.2, b7.1, b7.2, b13.1, b13.2, b41.1, b41.2, b61.1, b61.2]

lemma F_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Fgap := by
  have h1 := Real.strictConcave_binEntropy.concaveOn
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun δ : ℝ => (Real.log 41 - 49 / 48 * Real.log 49) * δ - 7 / 48 * Real.log 49) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    apply le_of_eq; ring
  have := h1.add h2
  have heq : Fgap = Real.binEntropy + fun δ : ℝ =>
      (Real.log 41 - 49 / 48 * Real.log 49) * δ - 7 / 48 * Real.log 49 := by
    funext δ
    simp only [Fgap, Pi.add_apply]; ring
  rw [heq]; exact this

lemma F_lower (δ : ℝ) (hδ : δ ∈ Set.Icc (39 / 100 : ℝ) (48 / 100)) : (5 : ℝ) / 10 ^ 5 ≤ Fgap δ := by
  have := F_concave.min_le_of_mem_Icc (x := 39 / 100) (y := 48 / 100) (z := δ)
    (by norm_num) (by norm_num) hδ
  exact le_trans (le_min F_left F_right) this

end BeatingGV42.Dev.A
end

section
set_option autoImplicit false

namespace BeatingGV42.Dev.B

lemma gibbs (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy x + x * Real.log (41 / 49) ≤ Real.log (90 / 49) := by
  obtain ⟨h0, h1⟩ := hx
  have l90 : Real.log (90 / 49) = Real.log 90 - Real.log 49 :=
    Real.log_div (by norm_num) (by norm_num)
  have l41 : Real.log (41 / 49) = Real.log 41 - Real.log 49 :=
    Real.log_div (by norm_num) (by norm_num)
  have pos : 0 < Real.log (90 / 49) := Real.log_pos (by norm_num)
  rcases h0.eq_or_lt with rfl | hxp
  · simpa using pos.le
  rcases h1.eq_or_lt with rfl | hx1
  · simp only [Real.binEntropy_one, zero_add, one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hy : 0 < 1 - x := by linarith
  have e1 := Real.log_le_sub_one_of_pos (show 0 < 41 / (90 * x) by positivity)
  have e2 := Real.log_le_sub_one_of_pos (show 0 < 49 / (90 * (1 - x)) by positivity)
  rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hxp.ne'] at e1
  rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hy.ne'] at e2
  have f1 : x * (41 / (90 * x) - 1) = 41 / 90 - x := by field_simp
  have f2 : (1 - x) * (49 / (90 * (1 - x)) - 1) = 49 / 90 - (1 - x) := by field_simp
  have g1 := mul_le_mul_of_nonneg_left e1 h0
  have g2 := mul_le_mul_of_nonneg_left e2 hy.le
  have hb : Real.binEntropy x = x * Real.log x⁻¹ + (1 - x) * Real.log (1 - x)⁻¹ := rfl
  rw [hb, Real.log_inv, Real.log_inv, l90, l41]
  nlinarith [g1, g2, f1, f2]

lemma gibbs_eq : Real.binEntropy (41 / 90) + 41 / 90 * Real.log (41 / 49) = Real.log (90 / 49) := by
  have hb : Real.binEntropy (41 / 90) =
      41 / 90 * Real.log (41 / 90)⁻¹ + (1 - 41 / 90) * Real.log (1 - 41 / 90)⁻¹ := rfl
  rw [hb, show (1 : ℝ) - 41 / 90 = 49 / 90 by norm_num, Real.log_inv, Real.log_inv,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  ring

lemma log_lt : Real.log (90 / 49) < Real.log 49 / 6 := by
  have h : Real.log ((90 / 49 : ℝ) ^ 6) < Real.log 49 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

end BeatingGV42.Dev.B
end

section
set_option autoImplicit false

namespace BeatingGV42

theorem chk_sec_4_5_inequalities :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, Real.binEntropy x + x * Real.log (41 / 49) ≤ Real.log (90 / 49)) ∧
    Real.binEntropy (41 / 90) + 41 / 90 * Real.log (41 / 49) = Real.log (90 / 49) ∧
    Real.log (90 / 49) < Real.log 49 / 6 ∧
    ∀ δ ∈ Set.Icc (39 / 100 : ℝ) (48 / 100),
      0 < Fgap δ ∧ 1 - δ < aGV δ ∧ aGV δ < 49 / 48 * (1 - δ) ∧
      49 / 48 * (1 - δ) ≤ 49 / 48 * (61 / 100) ∧ (49 / 48 : ℝ) * (61 / 100) < 1 ∧
      52 / 100 ≤ 1 - δ ∧ 1 / 3 < aGV δ := by
  refine ⟨Dev.B.gibbs, Dev.B.gibbs_eq, Dev.B.log_lt, fun δ hδ => ?_⟩
  obtain ⟨hl, hr⟩ := hδ
  have hF := Dev.A.F_lower δ ⟨hl, hr⟩
  have l49 : 0 < Real.log 49 := Real.log_pos (by norm_num)
  have l41 : Real.log (41 / 49) = Real.log 41 - Real.log 49 :=
    Real.log_div (by norm_num) (by norm_num)
  have g := Dev.B.gibbs δ ⟨by linarith, by linarith⟩
  have lt := Dev.B.log_lt
  have hF0 : 0 < Fgap δ := by linarith
  have a1 : 1 - δ < aGV δ := by
    unfold aGV
    have : (Real.binEntropy δ + δ * Real.log 41) / Real.log 49 < 1 / 6 + δ := by
      rw [div_lt_iff₀ l49]
      rw [l41] at g
      nlinarith
    linarith
  have a2 : aGV δ < 49 / 48 * (1 - δ) := by
    unfold aGV
    have : (49 * δ + 7) / 48 < (Real.binEntropy δ + δ * Real.log 41) / Real.log 49 := by
      rw [lt_div_iff₀ l49]
      unfold Fgap at hF0
      nlinarith
    linarith
  refine ⟨hF0, a1, a2, by linarith, by norm_num, by linarith, by linarith⟩

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_sec_4_5_inequalities := @BeatingGV42.chk_sec_4_5_inequalities
