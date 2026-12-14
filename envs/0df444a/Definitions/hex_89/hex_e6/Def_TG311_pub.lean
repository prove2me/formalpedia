-- Prove2me | Definitions.hex_89.hex_e6.Def_TG311_pub
-- name    : TG311_pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T09:43:57.480562+00:00
-- url     : https://prove2.me/theorems/89e6315f-8060-5f75-9cda-45b2c49098ad
-- title:
--   TG311_pub
-- statement:
--   [H, Thm 3.1.1] first case public gamma-free: typeI2_first + theorem_3_1_1_first
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_fe.hex_c1.Def_TG30a
import Definitions.hex_b0.hex_5b.Def_TG27
import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real

-- ==== MinorArcs/FirstChoiceTypeI2c.lean (typeI2_first) ====

variable [Fact TernaryGoldbach.PlattGRH]
  [Fact TernaryGoldbach.RamareMoebius]

open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

set_option maxHeartbeats 4000000 in
/-- **[H, (6.59)], our version**: for `q ≤ x^{1/3}/6`, at the parameters of (6.49),
`|S_{I,2}| ≤ 2.5106 x/√t + 2.8 · 2x/(δ₀φ(q)) + (15.267 log t + 21.46) · 2x/t + 0.556 x^{5/6}`. -/
theorem typeI2_first {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeI2 α (T ^ 3) (U1 T (delta0 δ * q)) (V1 T)‖ ≤
      2.5106 * (T ^ 3 / √(delta0 δ * q)) + 2.8 * (2 * T ^ 3 / (delta0 δ * Nat.totient q)) +
        (15.267 * Real.log (delta0 δ * q) + 21.46) * (2 * T ^ 3 / (delta0 δ * q)) +
        0.556 * (T ^ 2 * √T) := by
  obtain ⟨hδq, ht2, htT⟩ := first_choice_t hT h hqT
  have hq : 1 ≤ q := h.1
  set t := delta0 δ * q with ht
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hsT := sqrt_ge_2449 hT
  have hU := U1_ge hT ht0 htT
  have hU1 : (1 : ℝ) ≤ U1 T t := le_trans (by nlinarith) hU
  have hV1 := V1_ge hT0
  have hV2 := V1_le hT0
  have hUV := U1V1_le hT0 ht0
  have hUVx : (U1 T t : ℝ) * V1 T ≤ T ^ 3 := by
    refine hUV.trans (div_le_self (by positivity) ?_)
    have : (1 : ℝ) ≤ √t := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hqV : (q : ℝ) * V1 T ≤ 3 / 4 * T ^ 2 := by nlinarith
  have hQV : 16 * (V1 T : ℝ) ≤ 3 / 4 * T ^ 2 := by nlinarith
  have hV2e6 : (2.5e7 : ℝ) ≤ V1 T := by linarith
  have hmu := typeI2_mu_first (δ := δ) hT hq ht2 htT
  have hc0 := typeI2_c0_first hT hq hqT ht2 htT
  rw [← ht] at hmu
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hX : 0 ≤ 2 * T ^ 3 / t := by positivity
  have hS : 0 ≤ T ^ 3 / √t := by positivity
  have hK : 0 ≤ T ^ 2 * √T := by positivity
  by_cases hδ : |δ| ≤ 1 / (2 * c₂)
  · have hle := typeI2_le_small h (by positivity) hqV hQV hU1 hV2e6 hUVx hδ
    have hrest := typeI2_small_rest_first hT hq hqT ht2 htT
    refine hle.trans ?_
    nlinarith
  · push Not at hδ
    have hle := typeI2_le_large (ε := 0.07) h (by positivity) hqV hQV hU1 hV2e6 hUVx hδ.le
      (by norm_num) (by norm_num)
    have hrest := typeI2_large_rest_first hT hq hqT ht2 htT hδ.le
    simp only [] at hrest
    refine hle.trans ?_
    nlinarith

end TernaryGoldbach.MinorArcs

-- ==== MinorArcs/FirstChoiceFinal.lean (theorem_3_1_1_first) ====

open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

open TernaryGoldbach.Helfgott (eta2 S)

theorem Cxt_nonneg {T t : ℝ} (ht2 : 2 ≤ t) (htT : t ≤ T / 3) : 0 ≤ Cxt T t := by
  have ht0 : 0 < t := by linarith
  have hL := two_le_logL ht0 htT
  have : 0 ≤ Real.log (4 * t) := Real.log_nonneg (by linarith)
  unfold Cxt
  exact Real.log_nonneg (by have : 0 ≤ Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))) := by
                              positivity
                            linarith)

set_option maxHeartbeats 4000000 in
/-- **[H, Theorem 3.1.1] for `q ≤ x^{1/3}/6`**, in terms of `T = x^{1/3}`, with the corrected
constant `0.8764` (for [H]'s `0.5`) and `3.8 x^{5/6}` (for [H]'s `3.36 x^{5/6}`). -/
theorem theorem_3_1_1_first {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hqT : (q : ℝ) ≤ T / 6) :
    ‖S eta2 (T ^ 3) α‖ ≤
      ((0.27125 * Cxt T (delta0 δ * q) + 0.41415) * Real.log (delta0 δ * q) + 0.8764) /
          √(delta0 δ * Nat.totient q) * T ^ 3 +
        2.511 * T ^ 3 / √(delta0 δ * q) +
        2 * T ^ 3 / (delta0 δ * q) * ((q : ℝ) / Nat.totient q *
          (13 / 4 * Real.log (delta0 δ * q) + 7.82) + 13.66 * Real.log (delta0 δ * q) + 37.55) +
        3.8 * (T ^ 2 * √T) := by
  obtain ⟨hδq, ht2, htT⟩ := first_choice_t hT h hqT
  have hq : 1 ≤ q := h.1
  set t := delta0 δ * q with ht
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hd := delta0_ge δ
  have hsT := sqrt_ge_2449 hT
  have hT2 : 18 ≤ T ^ 2 := by nlinarith
  have hV4 : (V1 T : ℝ) ≤ T ^ 3 / 4 := by
    have := V1_le hT0
    have : 9 * T / 2 ≤ T ^ 3 / 4 := by
      have : T ^ 3 = T * T ^ 2 := by ring
      nlinarith
    linarith
  have hparts := norm_S_le_parts α (x := T ^ 3) (one_le_pow₀ (by linarith)) (U1 T t) (V1 T) hV4
  have hI1 := typeI1_first hT h hqT
  have hI2 := typeI2_first hT h hqT
  have hII := typeII_first hT h hqT
  rw [← ht] at hI1 hI2 hII
  have hmain := main_amgm hT ht2 htT (Cxt_nonneg ht2 htT)
  have hlog : 3 * Real.log (T ^ 3) ≤ 0.0001 * (T ^ 2 * √T) := by
    rw [Real.log_pow]; push_cast
    have := log_le_sqrt_sharp hT
    have : 9 * (0.0064 * √T) ≤ 0.0001 * (T ^ 2 * √T) := by
      have h0 : 0 ≤ √T := Real.sqrt_nonneg T
      have h1 : 576 ≤ T ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 h0]
    linarith
  -- The main term.
  have hx0 : 0 ≤ T ^ 3 / √(delta0 δ * Nat.totient q) := by positivity
  have hM : T ^ 3 / √(delta0 δ * Nat.totient q) *
      (√(Cxt T t * (Real.log t + 0.002) + Real.log (4 * t) / 2) *
        √(0.30214 * Real.log t + 0.7468)) ≤
      ((0.27125 * Cxt T t + 0.41415) * Real.log t + 0.8764) / √(delta0 δ * Nat.totient q) * T ^ 3 := by
    calc _ ≤ T ^ 3 / √(delta0 δ * Nat.totient q) *
          ((0.27125 * Cxt T t + 0.41415) * Real.log t + 0.8764) :=
          mul_le_mul_of_nonneg_left hmain hx0
      _ = _ := by ring
  -- `2x/(δ₀φ) ≥ 2x/t`.
  have hXφq : 2 * T ^ 3 / t ≤ 2 * T ^ 3 / (delta0 δ * Nat.totient q) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [ht]; exact mul_le_mul_of_nonneg_left hφq (by linarith)
  have hL : 2 * T ^ 3 / t * ((q : ℝ) / Nat.totient q * (13 / 4 * Real.log t + 7.82) +
      13.66 * Real.log t + 37.55) = 2 * T ^ 3 / (delta0 δ * Nat.totient q) *
        (13 / 4 * Real.log t + 7.82) + 2 * T ^ 3 / t * (13.66 * Real.log t + 37.55) := by
    rw [ht]; field_simp; ring
  rw [hL]
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hX : 0 ≤ 2 * T ^ 3 / t := by positivity
  have hS : 0 ≤ T ^ 3 / √t := by positivity
  have hK : 0 ≤ T ^ 2 * √T := by positivity
  have hS' : 2.511 * T ^ 3 / √t = 2.511 * (T ^ 3 / √t) := by ring
  rw [hS']
  -- `(3.25 log t + 1.22)(2x/(δ₀φ) - 2x/t) ≥ 0` (`7.82 = 3.8 + 2.8 + 1.22`).
  have hspill : (13 / 4 * Real.log t + 1.22) * (2 * T ^ 3 / t) ≤
      (13 / 4 * Real.log t + 1.22) * (2 * T ^ 3 / (delta0 δ * Nat.totient q)) :=
    mul_le_mul_of_nonneg_left hXφq (by positivity)
  nlinarith

end TernaryGoldbach.MinorArcs


