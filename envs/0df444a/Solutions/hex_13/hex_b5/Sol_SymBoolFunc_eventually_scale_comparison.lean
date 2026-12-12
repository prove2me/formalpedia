-- Prove2me | solution 1 for SymBoolFunc.eventually_scale_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:47.590941+00:00
-- url     : https://prove2.me/submissions/c526e34e-b84f-42ad-b342-86a6629a2573

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters

section

namespace SymBoolFunc

open Filter

theorem rpow_cube {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : (a ^ (p / 3)) ^ 3 = a ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem ellOf_le_three_sqrt {n : ℕ} (hn : 3 ≤ n) : ellOf n ≤ 3 * Real.sqrt n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Real.log_le_rpow_div (x := (n : ℝ) + 3) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 : Real.sqrt ((n : ℝ) + 3) ≤ Real.sqrt 2 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have h3 : Real.sqrt 2 ≤ 1.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [ellOf]
  calc Real.log ((n : ℝ) + 3) ≤ Real.sqrt ((n : ℝ) + 3) / (1 / 2) := h1
    _ = 2 * Real.sqrt ((n : ℝ) + 3) := by ring
    _ ≤ 2 * (Real.sqrt 2 * Real.sqrt n) := by gcongr
    _ ≤ 2 * (1.5 * Real.sqrt n) := by gcongr
    _ = 3 * Real.sqrt n := by ring

/-- Equation `eq:scale-comparison`, together with `r = Λ ℓ M`. -/
theorem eventually_scale_comparison__sol {Λs : ℝ} (hΛ : 1 ≤ Λs) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ scaleM Λs n ∧
      (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n ∧
      (n : ℝ) ≤ 4 * (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ∧
      Λs ≤ scaleLam Λs n ∧ scaleLam Λs n ≤ 6 * Λs ∧
      (deficitScale Λs n : ℝ) = scaleLam Λs n * ellOf n * scaleM Λs n := by
  filter_upwards [eventually_ge_atTop (max 3 ⌈(69 * Λs) ^ 2⌉₊)] with n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn69 : (69 * Λs) ^ 2 ≤ n := by
    have := le_trans (le_max_right _ _) hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  set ℓ := ellOf n with hℓ
  have hℓ1 : 1 < ℓ := ellOf_gt_one n
  set x := Λs ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * ℓ ^ (2 / 3 : ℝ) with hx
  have hx3 : x ^ 3 = Λs ^ 2 * n * ℓ ^ 2 := by
    rw [hx, mul_pow, mul_pow]
    rw [show (2 / 3 : ℝ) = 2 / 3 from rfl, rpow_cube (by linarith) 2, rpow_cube (by positivity) 1,
      rpow_cube (by linarith) 2]
    simp [Real.rpow_one]
  have hx1 : 1 ≤ x := by
    have h1 : 1 ≤ Λs ^ (2 / 3 : ℝ) := Real.one_le_rpow hΛ (by norm_num)
    have h2 : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h3 : 1 ≤ ℓ ^ (2 / 3 : ℝ) := Real.one_le_rpow hℓ1.le (by norm_num)
    rw [hx]; nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]
  set r := deficitScale Λs n with hr
  have hrx : x ≤ r := Nat.le_ceil x
  have hrx2 : (r : ℝ) ≤ 2 * x := by
    have h : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hr0 : (0 : ℝ) < r := by linarith
  -- n ≥ 8x
  have hsqrt : 69 * Λs ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hn69
  have hℓs := ellOf_le_three_sqrt hn3
  have hn8x : 8 * x ≤ n := by
    have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
    have hΛs2 : (69 * Λs) ^ 2 ≤ n := hn69
    have hℓ2 : ℓ ^ 2 ≤ 9 * n := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hcube : (8 * x) ^ 3 ≤ (n : ℝ) ^ 3 := by
      rw [mul_pow, hx3]
      have : 512 * (Λs ^ 2 * ℓ ^ 2) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) (by linarith) (by norm_num)).mp hcube
  have hnr4 : 4 ≤ (n : ℝ) / r := by rw [le_div_iff₀ hr0]; linarith
  set y := Real.sqrt ((n : ℝ) / r) with hy
  have hy2 : 2 ≤ y := by
    rw [hy, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hnr4
  set M := scaleM Λs n with hM
  have hMy : (M : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyM : y < M + 1 := Nat.lt_floor_add_one y
  have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast hy2)
  have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hysq : y ^ 2 = (n : ℝ) / r := Real.sq_sqrt (by positivity)
  have hMsq : (M : ℝ) ^ 2 * r ≤ n := by
    have : (M : ℝ) ^ 2 ≤ (n : ℝ) / r := by rw [← hysq]; gcongr
    rwa [le_div_iff₀ hr0] at this
  have hMsq2 : (n : ℝ) ≤ 4 * (M : ℝ) ^ 2 * r := by
    have h1 : (n : ℝ) / r < ((M : ℝ) + 1) ^ 2 := by rw [← hysq]; gcongr
    have h2 : ((M : ℝ) + 1) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by nlinarith
    rw [div_lt_iff₀ hr0] at h1; nlinarith
  have hRdef : scaleR Λs n = r / M := rfl
  have hM0 : (0 : ℝ) < M := by linarith
  have hLam : scaleLam Λs n = r / M / ℓ := rfl
  refine ⟨hM2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRdef, show (M : ℝ) ^ 3 * (r / M) = M ^ 2 * r by field_simp]; exact hMsq
  · rw [hRdef, show 4 * (M : ℝ) ^ 3 * (r / M) = 4 * M ^ 2 * r by field_simp]; exact hMsq2
  · -- Λs ℓ M ≤ r
    rw [hLam, le_div_iff₀ (by linarith), le_div_iff₀ hM0]
    have : (Λs * ℓ * M) ^ 2 ≤ (r : ℝ) ^ 2 := by
      have h1 : (Λs * ℓ * M) ^ 2 * r ≤ Λs ^ 2 * ℓ ^ 2 * n := by
        have := mul_le_mul_of_nonneg_left hMsq (by positivity : (0 : ℝ) ≤ Λs ^ 2 * ℓ ^ 2)
        nlinarith
      have h2 : Λs ^ 2 * ℓ ^ 2 * n ≤ (r : ℝ) ^ 3 := by
        rw [show Λs ^ 2 * ℓ ^ 2 * n = x ^ 3 by rw [hx3]; ring]
        exact pow_le_pow_left₀ (by linarith) hrx 3
      have h3 : (Λs * ℓ * M) ^ 2 * r ≤ (r : ℝ) ^ 2 * r := by nlinarith
      exact le_of_mul_le_mul_right h3 hr0
    have := (pow_le_pow_iff_left₀ (by positivity) hr0.le (by norm_num)).mp this
    linarith
  · -- r ≤ 6 Λs ℓ M
    rw [hLam, div_le_iff₀ (by linarith), div_le_iff₀ hM0]
    have hx0 : 0 ≤ x := by linarith
    have h1 : (r : ℝ) ^ 3 ≤ 9 * (Λs ^ 2 * ℓ ^ 2 * n) := by
      have e : Λs ^ 2 * ℓ ^ 2 * n = x ^ 3 := by rw [hx3]; ring
      have h8 : (r : ℝ) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ hr0.le hrx2 3
      have e8 : (2 * x) ^ 3 = 8 * x ^ 3 := by ring
      have hx30 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
      rw [e]; linarith
    have h3 : (r : ℝ) ^ 2 * r ≤ (6 * Λs * ℓ * M) ^ 2 * r := by
      have hc : 0 ≤ 9 * (Λs ^ 2 * ℓ ^ 2) := by positivity
      have h4 := mul_le_mul_of_nonneg_left hMsq2 hc
      calc (r : ℝ) ^ 2 * r = (r : ℝ) ^ 3 := by ring
        _ ≤ 9 * (Λs ^ 2 * ℓ ^ 2 * n) := h1
        _ = 9 * (Λs ^ 2 * ℓ ^ 2) * n := by ring
        _ ≤ 9 * (Λs ^ 2 * ℓ ^ 2) * (4 * (M : ℝ) ^ 2 * r) := h4
        _ = (6 * Λs * ℓ * M) ^ 2 * r := by ring
    have h2 : (r : ℝ) ^ 2 ≤ (6 * Λs * ℓ * M) ^ 2 := le_of_mul_le_mul_right h3 hr0
    have := (pow_le_pow_iff_left₀ hr0.le (by positivity) (by norm_num)).mp h2
    linarith
  · rw [hLam]; field_simp

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.eventually_scale_comparison__sol := @SymBoolFunc.eventually_scale_comparison__sol
