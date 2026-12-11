-- Prove2me | Definitions.hex_35.hex_b9.Def_V2Xj_FirstChoiceTypeI
-- name    : V2Xj_FirstChoiceTypeI
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T16:10:33.969656+00:00
-- url     : https://prove2.me/theorems/35b9aa24-e412-5f0f-8ac0-457e72c378ac
-- title:
--   V2Xj_FirstChoiceTypeI
-- statement:
--   [H,§6.2] First choice Type I (c0=31.521)

import Mathlib
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Definitions.hex_78.hex_41.Def_V2D_TypeI
import Definitions.hex_66.hex_3e.Def_V2E_BlockSums
import Definitions.hex_c7.hex_c6.Def_V2F_TypeIProof
import Definitions.hex_8e.hex_27.Def_V2I0_EtaNormBound
import Definitions.hex_bd.hex_d5.Def_V2J_TypeITotal
import Definitions.hex_d5.hex_0b.Def_TGRZ_TG17_FCParams
open MeasureTheory
open scoped BigOperators Classical
open Real Finset

set_option maxHeartbeats 4000000

namespace TernaryGoldbach.MinorArcs

noncomputable instance instFactPlattGRH_v2 : Fact TernaryGoldbach.PlattGRH :=
  ⟨WeakGoldbach.platt_grh_verification⟩

theorem log_le_div_exp {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / rexp 1 := by
  have := Real.log_le_sub_one_of_pos (show 0 < y / rexp 1 by positivity)
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
  linarith

theorem fourth_root_facts {T : ℝ} (hT : 6e6 ≤ T) :
    49.47 ≤ √(√T) ∧ √T = √(√T) ^ 2 ∧ T = √(√T) ^ 4 := by
  have hT0 : 0 ≤ T := by linarith
  have h1 : √T = √(√T) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have h2 : T = √(√T) ^ 4 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, ← h1, Real.sq_sqrt hT0]
  refine ⟨?_, h1, h2⟩
  rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _), Real.le_sqrt (by norm_num) hT0]
  norm_num; linarith


theorem first_choice_t {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hqT : (q : ℝ) ≤ T / 6) :
    |δ| * q ≤ 4 * T / 3 ∧ 2 ≤ delta0 δ * q ∧ delta0 δ * q ≤ T / 3 := by
  obtain ⟨hq, -, -, hδQ, -⟩ := h
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hδq : |δ| * q ≤ 4 * T / 3 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < T ^ 3 by positivity),
      div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hδQ
    have : |δ| * q * (3 / 4 * T ^ 2) ≤ 4 * T / 3 * (3 / 4 * T ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  refine ⟨hδq, ?_, ?_⟩
  · unfold delta0; nlinarith [le_max_left 2 (|δ| / 4)]
  · unfold delta0
    rcases le_total 2 (|δ| / 4) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

theorem ite_eq_right_p {c : Prop} [Decidable c] {a b : ℝ} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

theorem sqrt_c₀_bounds : 5.6143 ≤ √c₀ ∧ √c₀ ≤ 5.6144 := by
  unfold c₀
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem c₂_bounds : 0.6714 ≤ c₂ ∧ c₂ ≤ 0.6715 := by
  obtain ⟨h1, h2⟩ := sqrt_c₀_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  unfold c₂
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- `log T ≤ 0.0298 √T` for `T ≥ 6·10⁶`. -/
theorem log_le_sqrt_mul {T : ℝ} (hT : 6e6 ≤ T) : Real.log T ≤ 0.0298 * √T := by
  obtain ⟨hr, hsT, hTr⟩ := fourth_root_facts hT
  set r := √(√T)
  have hr0 : 0 < r := by linarith
  have h1 : Real.log T = 4 * Real.log r := by rw [hTr, Real.log_pow]; push_cast; ring
  have h2 := log_le_div_exp hr0
  have h4 : (2.718 : ℝ) ≤ rexp 1 := by have := Real.exp_one_gt_d9; linarith
  have h5 : r / rexp 1 ≤ r / 2.718 := div_le_div_of_nonneg_left hr0.le (by norm_num) h4
  have h6 : r / 2.718 ≤ 0.36792 * r := by rw [div_le_iff₀ (by norm_num)]; nlinarith
  rw [h1, hsT]
  nlinarith

theorem logPlus_eq_zero {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1) : logPlus y = 0 :=
  max_eq_right (Real.log_nonpos hy0 hy)

theorem logPlus_le_log {y : ℝ} (hy : 1 ≤ y) : logPlus y = Real.log y :=
  max_eq_left (Real.log_nonneg hy)

theorem eta2'L1_le : eta2'L1 ≤ 5.5452 := by
  unfold eta2'L1; have := Real.log_two_lt_d9; linarith

theorem log_le_of_le_exp_bound {y : ℝ} (hy : 0 < y) {a b : ℝ} (h : y ≤ a) (_ha : 0 < a)
    (hb : Real.log a ≤ b) : Real.log y ≤ b := (Real.log_le_log hy h).trans hb

/-- `log 16 ≤ 2.7726`. -/
theorem log_sixteen_le : Real.log 16 ≤ 2.7726 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9; push_cast; linarith

/-- `log a ≤ 2.7726 + (a/16 - 1)` (tangent line at `16`). -/
theorem log_le_tangent16 {a : ℝ} (ha : 0 < a) : Real.log a ≤ 2.7726 + (a / 16 - 1) := by
  have := Real.log_le_sub_one_of_pos (show 0 < a / 16 by positivity)
  rw [Real.log_div ha.ne' (by norm_num)] at this
  have := log_sixteen_le
  linarith

set_option maxHeartbeats 4000000 in
/-- (4.41) at the parameters of (6.49): at most `0.0139 x^{5/6}`. -/
theorem bound_4_41_first {T U : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : 1 ≤ q) (hqT : (q : ℝ) ≤ T / 6)
    (hU1 : 0.1924 * (T * √T) ≤ U) (hU2 : U ≤ 0.0786 * T ^ 2) :
    bound_4_41 (T ^ 3) q U ≤ 0.0139 * (T ^ 2 * √T) := by
  have hT0 : 0 < T := by linarith
  set S := √T with hS
  have hS0 : 2449 ≤ S := sqrt_ge_2449 hT
  have hTS : T = S ^ 2 := (Real.sq_sqrt hT0.le).symm
  have hlogT := log_le_sqrt_mul hT
  rw [← hS] at hlogT
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU1
  obtain ⟨hc2a, hc2b⟩ := c₂_bounds
  obtain ⟨hc0a, hc0b⟩ := sqrt_c₀_bounds
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have hη := eta2'L1_le
  have hη0 := eta2'L1_pos
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hx : T ^ 3 = S ^ 6 := by rw [hTS]; ring
  have hTS3 : T * √T = S ^ 3 := by rw [← hS, hTS]; ring
  rw [hTS3] at hU1
  replace hU2 : U ≤ 0.0786 * S ^ 4 := by
    calc U ≤ 0.0786 * T ^ 2 := hU2
      _ = 0.0786 * S ^ 4 := by rw [hTS]; ring
  replace hqT : (q : ℝ) ≤ S ^ 2 / 6 := by rw [← hTS]; exact hqT
  have hS5 : T ^ 2 * √T = S ^ 5 := by rw [← hS, hTS]; ring
  rw [hS5]
  unfold bound_4_41
  simp only []
  rw [hx]
  have hlogT' : Real.log (S ^ 2) ≤ 0.0298 * S := by rw [← hTS]; exact hlogT
  have hlogS : Real.log S ≤ 0.0149 * S := by
    rw [Real.log_pow] at hlogT'; push_cast at hlogT'; linarith
  have hS0' : 0 < S := by linarith
  -- `c₁ ≤ 1.0000001`.
  set c₁ := 1 + eta2'L1 / (S ^ 6 / U) with hc₁
  have hc1 : 1 ≤ c₁ := by have : 0 ≤ eta2'L1 / (S ^ 6 / U) := by positivity
                          linarith
  have hc1' : c₁ ≤ 1.0000001 := by
    have : eta2'L1 / (S ^ 6 / U) ≤ 1e-7 := by
      rw [div_le_iff₀ (by positivity)]
      have : S ^ 6 / U ≥ 12.72 * S ^ 2 := by
        rw [ge_iff_le, le_div_iff₀ hU0]
        have : 12.72 * S ^ 2 * U ≤ 12.72 * S ^ 2 * (0.0786 * S ^ 4) := by gcongr
        nlinarith [pow_pos hS0' 6]
      nlinarith [pow_pos hS0' 2]
    linarith
  have hsq1 : √(c₀ * c₁) ≤ 5.657 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : c₀ = √c₀ ^ 2 := (Real.sq_sqrt (by norm_num [c₀])).symm
    have : √c₀ ^ 2 ≤ 5.6144 ^ 2 := pow_le_pow_left₀ (by linarith) hc0b 2
    have hc00 : (0 : ℝ) < c₀ := by norm_num [c₀]
    nlinarith
  have hA : 2 * √(c₀ * c₁) / π ≤ 3.6015 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hA0 : 0 ≤ 2 * √(c₀ * c₁) / π := by positivity
  -- Term a.
  have ta : 2 * √(c₀ * c₁) / π * U * Real.log (rexp 1 * S ^ 6 / U) ≤ 0.01297 * S ^ 5 := by
    have hl : Real.log (rexp 1 * S ^ 6 / U) ≤ 2.66 + 0.0447 * S := by
      have h1 : rexp 1 * S ^ 6 / U ≤ 14.13 * S ^ 3 := by
        rw [div_le_iff₀ hU0]
        have : 14.13 * S ^ 3 * (0.1924 * S ^ 3) ≤ 14.13 * S ^ 3 * U := by gcongr
        nlinarith [pow_pos hS0' 6]
      have h2 : Real.log (14.13 * S ^ 3) ≤ 2.66 + 0.0447 * S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have := log_le_tangent16 (show (0 : ℝ) < 14.13 by norm_num)
        push_cast; nlinarith
      exact (Real.log_le_log (by positivity) h1).trans h2
    have hl0 : 0 ≤ Real.log (rexp 1 * S ^ 6 / U) := Real.log_nonneg (by
      rw [le_div_iff₀ hU0]
      have h1 : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : S ^ 6 ≤ rexp 1 * S ^ 6 := le_mul_of_one_le_left (by positivity) (by linarith)
      have h3 : 0 ≤ S ^ 4 := by positivity
      linarith)
    calc 2 * √(c₀ * c₁) / π * U * Real.log (rexp 1 * S ^ 6 / U)
        ≤ 3.6015 * (0.0786 * S ^ 4) * (2.66 + 0.0447 * S) := by gcongr
      _ ≤ 0.01297 * S ^ 5 := by nlinarith [pow_pos hS0' 4]
  -- Term b vanishes.
  have tb : 3 * c₁ / 2 * (S ^ 6 / q) * logPlus (U / (c₂ * S ^ 6 / q)) * Real.log (q / c₂) = 0 := by
    rw [logPlus_eq_zero (by positivity)]
    · ring
    rw [div_le_one (by positivity), le_div_iff₀ (by positivity)]
    have : U * q ≤ 0.0786 * S ^ 4 * (S ^ 2 / 6) := mul_le_mul hU2 hqT (by positivity) (by positivity)
    nlinarith [pow_pos hS0' 6]
  -- Term c.
  have tc : (2 * eta2'L1 / π * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * S ^ 6))) *
      Real.log (S ^ 6) + 2 * √(c₀ * c₁) / π * (√3 + 1 / 2 * logPlus (U / (q / 2))) *
        Real.log (q / c₂)) * q ≤ 0.00004 * S ^ 5 := by
    have hmax : max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * S ^ 6))) = 1 := by
      refine max_eq_left ?_
      have harg : c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * S ^ 6) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have he3 : rexp 3 ≤ 20.1 := by
          calc rexp 3 = rexp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
            _ ≤ 20.1 := by norm_num
        have hq2 : (q : ℝ) ^ 2 ≤ S ^ 4 := by nlinarith
        have : c₀ * rexp 3 * q ^ 2 ≤ 32 * 20.1 * S ^ 4 := by
          have : c₀ ≤ 32 := by norm_num [c₀]
          gcongr
        have : 2 * (4 * π * eta2'L1 * S ^ 6) ≥ 2 * (4 * 3.1415 * 5.5 * S ^ 6) := by
          have : (5.5 : ℝ) ≤ eta2'L1 := by unfold eta2'L1; have := Real.log_two_gt_d9; linarith
          gcongr
        nlinarith [pow_pos hS0' 4, pow_pos hS0' 6]
      have := Real.log_le_sub_one_of_pos (show 0 < c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * S ^ 6) by
        have : (0 : ℝ) < c₀ := by norm_num [c₀]
        positivity)
      linarith
    rw [hmax]
    have hlx : Real.log (S ^ 6) ≤ 0.0894 * S := by rw [Real.log_pow]; push_cast; linarith
    have hlp : logPlus (U / (q / 2)) ≤ 0.0596 * S := by
      unfold logPlus
      refine max_le ?_ (by positivity)
      have h1 : U / (q / 2) ≤ S ^ 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos hS0' 4]
      calc Real.log (U / (q / 2)) ≤ Real.log (S ^ 4) := Real.log_le_log (by positivity) h1
        _ ≤ 0.0596 * S := by rw [Real.log_pow]; push_cast; linarith
    have hlq : Real.log (q / c₂) ≤ 0.0298 * S := by
      have h1 : (q : ℝ) / c₂ ≤ S ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact (Real.log_le_log (by positivity) h1).trans hlogT'
    have hlq0 : 0 ≤ Real.log (q / c₂) := Real.log_nonneg (by
      rw [le_div_iff₀ (by linarith)]; linarith)
    have hη' : 2 * eta2'L1 / π ≤ 3.5304 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hs3 : √3 ≤ 1.7321 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc (2 * eta2'L1 / π * 1 * Real.log (S ^ 6) + 2 * √(c₀ * c₁) / π *
          (√3 + 1 / 2 * logPlus (U / (q / 2))) * Real.log (q / c₂)) * q
        ≤ (3.5304 * 1 * (0.0894 * S) + 3.6015 * (1.7321 + 1 / 2 * (0.0596 * S)) * (0.0298 * S)) *
            (S ^ 2 / 6) := by
          have : 0 ≤ Real.log (S ^ 6) := Real.log_nonneg (one_le_pow₀ (by linarith))
          have : 0 ≤ logPlus (U / (q / 2)) := logPlus_nonneg _
          gcongr
      _ ≤ 0.00004 * S ^ 5 := by nlinarith [pow_pos hS0' 3, pow_pos hS0' 4, pow_pos hS0' 5]
  -- Term d.
  have td : 3 * c₁ / 2 * √(2 * S ^ 6 / c₂) * Real.log (2 * S ^ 6 / c₂) ≤ 0.0001 * S ^ 5 := by
    have h1 : √(2 * S ^ 6 / c₂) ≤ 1.7325 * S ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
      nlinarith [pow_pos hS0' 6]
    have h2 : Real.log (2 * S ^ 6 / c₂) ≤ 1.11 + 0.0894 * S := by
      have : 2 * S ^ 6 / c₂ ≤ 3.0013 * S ^ 6 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hS0' 6]
      refine (Real.log_le_log (by positivity) this).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := log_le_div_exp (show (0 : ℝ) < 3.0013 by norm_num)
      have : 3.0013 / rexp 1 ≤ 3.0013 / 2.7182818283 := div_le_div_of_nonneg_left (by norm_num)
        (by norm_num) he'.le
      push_cast; nlinarith
    have h0 : 0 ≤ Real.log (2 * S ^ 6 / c₂) := Real.log_nonneg (by
      rw [le_div_iff₀ (by linarith)]; nlinarith [pow_pos hS0' 6])
    calc 3 * c₁ / 2 * √(2 * S ^ 6 / c₂) * Real.log (2 * S ^ 6 / c₂)
        ≤ 3 * 1.0000001 / 2 * (1.7325 * S ^ 3) * (1.11 + 0.0894 * S) := by gcongr
      _ ≤ 0.0001 * S ^ 5 := by nlinarith [pow_pos hS0' 3, pow_pos hS0' 4]
  -- Term e.
  have te : 20 * c₀ * c₂ ^ (3 / 2 : ℝ) / (3 * π ^ 2) * √(2 * S ^ 6) *
      Real.log (2 * rexp 1 * S ^ 6 / c₂) ≤ 0.00062 * S ^ 5 := by
    have hc32 : c₂ ^ (3 / 2 : ℝ) ≤ 0.551 := by
      have hc0 : 0 ≤ c₂ := by linarith
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hc0 (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have : √c₂ ≤ 0.8195 := by rw [Real.sqrt_le_left (by norm_num)]; nlinarith
      nlinarith [Real.sqrt_nonneg c₂]
    have h1 : 20 * c₀ * c₂ ^ (3 / 2 : ℝ) / (3 * π ^ 2) ≤ 11.8 := by
      rw [div_le_iff₀ (by positivity)]
      have : c₀ = 31.521 := rfl
      rw [this]
      have : (0 : ℝ) ≤ c₂ ^ (3 / 2 : ℝ) := by positivity
      nlinarith
    have h2 : √(2 * S ^ 6) ≤ 1.4143 * S ^ 3 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [pow_pos hS0' 6]
    have h3 : Real.log (2 * rexp 1 * S ^ 6 / c₂) ≤ 2.1 + 0.0894 * S := by
      have : 2 * rexp 1 * S ^ 6 / c₂ ≤ 8.16 * S ^ 6 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hS0' 6]
      refine (Real.log_le_log (by positivity) this).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h8 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8.16 / 8 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow] at h8
      have := Real.log_two_lt_d9
      push_cast at h8; push_cast; nlinarith
    have h0 : 0 ≤ Real.log (2 * rexp 1 * S ^ 6 / c₂) := Real.log_nonneg (by
      rw [le_div_iff₀ (by linarith)]; nlinarith [pow_pos hS0' 6])
    have : (0 : ℝ) ≤ 20 * c₀ * c₂ ^ (3 / 2 : ℝ) / (3 * π ^ 2) := by
      have : (0 : ℝ) < c₀ := by norm_num [c₀]
      positivity
    calc _ ≤ 11.8 * (1.4143 * S ^ 3) * (2.1 + 0.0894 * S) := by gcongr
      _ ≤ 0.00062 * S ^ 5 := by nlinarith [pow_pos hS0' 3, pow_pos hS0' 4]
  have := pow_pos hS0' 5
  linarith

theorem delta0_ge (δ : ℝ) : 2 ≤ delta0 δ := le_max_left _ _

/-- `min(1, c₀/(πδ)²) ≤ 2/δ₀`. -/
theorem minInv_le_delta0 (δ : ℝ) : minInv c₀ (π * δ) ≤ 2 / delta0 δ := by
  have hpi := Real.pi_gt_d4
  have h1 : minInv c₀ (π * δ) ≤ 1 := by
    unfold minInv; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold delta0
  rcases le_total 2 (|δ| / 4) with h | h
  · rw [max_eq_right h]
    have hδ0 : δ ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
    unfold minInv
    rw [ite_eq_right_p (mul_ne_zero Real.pi_pos.ne' hδ0)]
    refine (min_le_right _ _).trans ?_
    have hδ2 : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow, ← hδ2]
    have : c₀ = 31.521 := rfl
    rw [this]
    have h8 : 8 * |δ| ≤ |δ| ^ 2 := by nlinarith
    have hp2 : 9.8 ≤ π ^ 2 := by nlinarith
    nlinarith
  · rw [max_eq_left h]; linarith

/-- `|(log·η₂)^(-δ/2)|`-bound `≤ 0.6138 · 2/δ₀`. -/
theorem logFB_le_delta0 (δ : ℝ) : logFourierBound δ ≤ 0.6138 * (2 / delta0 δ) := by
  have hpi := Real.pi_gt_d4
  have hl4 : 2 - Real.log 4 ≤ 0.6138 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9; push_cast; linarith
  have h1 : logFourierBound δ ≤ 2 - Real.log 4 := by
    unfold logFourierBound; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold delta0
  rcases le_total 2 (|δ| / 4) with h | h
  · rw [max_eq_right h]
    have hδ0 : δ ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
    unfold logFourierBound
    rw [ite_eq_right_p hδ0]
    refine (min_le_right _ _).trans ?_
    have hδ2 : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    rw [div_le_iff₀ (by positivity), mul_pow, ← hδ2]
    have := Real.log_two_lt_d9
    have : 0.6138 * (2 / (|δ| / 4)) * (π ^ 2 * |δ| ^ 2) = 4.9104 * π ^ 2 * |δ| := by
      field_simp; norm_num
    rw [this]
    nlinarith
  · rw [max_eq_left h, show (2 : ℝ) / 2 = 1 by norm_num]; linarith

theorem muBound_le_one (U : ℝ) (q : ℕ) : muBound U q ≤ 1 := by
  unfold muBound; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- `μ L ≤ 2.8(2q/φ(2q)) + max(L - log(M/2q²), 0)` for `μ = muBound M q`, `L ≥ 0`. -/
theorem muBound_mul_le {M L : ℝ} {q : ℕ} (hq : 1 ≤ q) (hM : 0 < M) (_hL : 0 ≤ L) :
    muBound M q * L ≤ 2.8 * (2 * q / Nat.totient (2 * q)) +
      max (L - Real.log (M / (2 * q ^ 2))) 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient (2 * q) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have ha : 0 ≤ 2.8 * (2 * (q : ℝ) / Nat.totient (2 * q)) := by positivity
  unfold muBound
  split_ifs with h
  · set ℓ := Real.log (M / (2 * q ^ 2))
    have hℓ : 0 < ℓ := Real.log_pos (by rw [one_lt_div (by positivity)]; exact h)
    set a := 2.8 * (2 * (q : ℝ) / Nat.totient (2 * q))
    have hm0 : 0 ≤ min 1 (a / ℓ) := le_min zero_le_one (by positivity)
    have hm1 : min 1 (a / ℓ) * ℓ ≤ a := by
      calc min 1 (a / ℓ) * ℓ ≤ a / ℓ * ℓ := mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ.le
        _ = a := by field_simp
    have hm2 : min 1 (a / ℓ) * (L - ℓ) ≤ max (L - ℓ) 0 := by
      rcases le_total 0 (L - ℓ) with h' | h'
      · calc min 1 (a / ℓ) * (L - ℓ) ≤ 1 * (L - ℓ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) h'
          _ ≤ max (L - ℓ) 0 := by rw [one_mul]; exact le_max_left _ _
      · exact (mul_nonpos_of_nonneg_of_nonpos hm0 h').trans (le_max_right _ _)
    have : min 1 (a / ℓ) * L = min 1 (a / ℓ) * ℓ + min 1 (a / ℓ) * (L - ℓ) := by ring
    linarith
  · push Not at h
    have hℓ : Real.log (M / (2 * q ^ 2)) ≤ 0 :=
      Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; exact h)
    have : L ≤ max (L - Real.log (M / (2 * q ^ 2))) 0 :=
      le_trans (by linarith) (le_max_left _ _)
    linarith

theorem totient_le_totient_two_mul (q : ℕ) : Nat.totient q ≤ Nat.totient (2 * q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  exact Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd (dvd_mul_left q 2))

/-- `x·μ_{2q}/φ(2q) ≤ 2x/(δ₀φ(q))` where `μ = min(1, c₀/(πδ)²)`. -/
theorem xphi_le {x δ : ℝ} {q : ℕ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    x / (2 * q) * minInv c₀ (π * δ) * (2 * q / Nat.totient (2 * q)) ≤
      2 * x / (delta0 δ * Nat.totient q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hφ2 : (Nat.totient q : ℝ) ≤ Nat.totient (2 * q) := by
    exact_mod_cast totient_le_totient_two_mul q
  have hm := minInv_le_delta0 δ
  have hm0 : 0 ≤ minInv c₀ (π * δ) := by
    unfold minInv; split_ifs
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by norm_num [c₀]) (sq_nonneg _))
  have hd := delta0_ge δ
  have e : x / (2 * q) * minInv c₀ (π * δ) * (2 * q / Nat.totient (2 * q)) =
      x * minInv c₀ (π * δ) / Nat.totient (2 * q) := by field_simp
  rw [e]
  calc x * minInv c₀ (π * δ) / Nat.totient (2 * q) ≤ x * (2 / delta0 δ) / Nat.totient q := by
        gcongr
    _ = _ := by field_simp

/-- `x μ/(2q) ≤ x/t`, `t = δ₀q`. -/
theorem xq_le {x δ : ℝ} {q : ℕ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    x / (2 * q) * minInv c₀ (π * δ) ≤ x / (delta0 δ * q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hm := minInv_le_delta0 δ
  have hd := delta0_ge δ
  calc x / (2 * q) * minInv c₀ (π * δ) ≤ x / (2 * q) * (2 / delta0 δ) := by gcongr
    _ = _ := by field_simp

/-- `log(2q²x/U²) ≤ 2 log t + 2.63` at the parameters of (6.49). -/
theorem log_xq_U_le {T t : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (ht2 : 2 ≤ t) (htT : t ≤ T / 3)
    (hq : 1 ≤ q) (hqt : 2 * (q : ℝ) ≤ t) :
    Real.log (T ^ 3 / U1 T t) - Real.log (U1 T t / (2 * q ^ 2)) ≤ 2 * Real.log t + 2.63 := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hU := U1_ge hT ht0 htT
  have hsT := sqrt_ge_2449 hT
  have hU0 : 0 < (U1 T t : ℝ) := lt_of_lt_of_le (by positivity) hU
  set Ur := T ^ 2 / (9 * √t) with hUr
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hfl : Ur - 1 ≤ (U1 T t : ℝ) := by
    unfold U1; have := Nat.lt_floor_add_one Ur; linarith
  have hUrge : 0.19245 * (T * √T) ≤ Ur := by
    have := U1_real_ge hT ht0 htT; have := sqrt3_div9
    have : 0 ≤ T * √T := by positivity
    nlinarith
  have hUr1 : 1 ≤ 1e-6 * Ur := by nlinarith
  have hUge : 0.999999 * Ur ≤ U1 T t := by linarith
  rw [← Real.log_div (by positivity) (by positivity)]
  have e : T ^ 3 / U1 T t / (U1 T t / (2 * q ^ 2)) = 2 * q ^ 2 * T ^ 3 / (U1 T t) ^ 2 := by
    field_simp
  rw [e]
  have hst2 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hUr2 : Ur ^ 2 * (81 * t) = T ^ 4 := by
    simp only [hUr]; rw [div_pow, mul_pow, hst2]; field_simp; norm_num
  have h1 : 2 * q ^ 2 * T ^ 3 / (U1 T t : ℝ) ^ 2 ≤ 13.6 * t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (0.999999 * Ur) ^ 2 ≤ (U1 T t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hUge 2
    have h3 : (q : ℝ) ^ 2 ≤ t ^ 2 / 4 := by nlinarith
    -- `2q²T³ ≤ t²T³/2` and `13.6 t² U² ≥ 13.6 t² · 0.999998 T⁴/(81t)`.
    have h4 : 13.6 * t ^ 2 * (0.999999 * Ur) ^ 2 * (81 * t) = 13.6 * 0.999998000001 * t ^ 2 * T ^ 4 := by
      rw [← hUr2]; ring
    have h5 : t ^ 2 / 2 * T ^ 3 * (81 * t) ≤ 13.6 * 0.999998000001 * t ^ 2 * T ^ 4 := by
      have : t * (81 / 2) ≤ 13.6 * 0.999998000001 * T := by linarith
      have : 0 < t ^ 2 * T ^ 3 := by positivity
      nlinarith
    have h6 : 2 * q ^ 2 * T ^ 3 ≤ t ^ 2 / 2 * T ^ 3 := by nlinarith [pow_pos hT0 3]
    have h7 : 13.6 * t ^ 2 * (0.999999 * Ur) ^ 2 ≤ 13.6 * t ^ 2 * (U1 T t : ℝ) ^ 2 := by gcongr
    nlinarith
  calc Real.log (2 * q ^ 2 * T ^ 3 / (U1 T t) ^ 2) ≤ Real.log (13.6 * t ^ 2) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log 13.6 + 2 * Real.log t := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 2 * Real.log t + 2.63 := by
        have := log_le_tangent16 (show (0 : ℝ) < 13.6 by norm_num)
        linarith

/-- The `c₀(1/2 - 2/π²)(…)` term of `typeI1_le` at the parameters: `≤ 0.0001 x^{5/6}`. -/
theorem typeI1_c0_term_le {T U : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : 1 ≤ q) (hU1 : 1 ≤ U)
    (hU2 : U ≤ 0.0786 * T ^ 2) :
    c₀ * (1 / 2 - 2 / π ^ 2) * (U ^ 2 / (4 * q * T ^ 3) * Real.log (rexp (1 / 2) * T ^ 3 / U) +
      1 / rexp 1) ≤ 0.0001 * (T ^ 2 * √T) := by
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsT := sqrt_ge_2449 hT
  have hlog := log_le_sqrt_mul hT
  have hpi := Real.pi_gt_three
  have hc : c₀ * (1 / 2 - 2 / π ^ 2) ≤ 15.8 := by
    have : 0.1 ≤ 2 / π ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have : c₀ = 31.521 := rfl
    rw [this]; nlinarith
  have hc0 : 0 ≤ c₀ * (1 / 2 - 2 / π ^ 2) := by
    have : 2 / π ^ 2 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have : (0 : ℝ) < c₀ := by norm_num [c₀]
    have : 0 ≤ 1 / 2 - 2 / π ^ 2 := by linarith
    positivity
  have hl : Real.log (rexp (1 / 2) * T ^ 3 / U) ≤ 1 / 2 + 3 * (0.0298 * √T) := by
    have h1 : rexp (1 / 2) * T ^ 3 / U ≤ rexp (1 / 2) * T ^ 3 := div_le_self (by positivity) hU1
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
    push_cast; linarith
  have hl0 : 0 ≤ Real.log (rexp (1 / 2) * T ^ 3 / U) := Real.log_nonneg (by
    rw [le_div_iff₀ (by linarith)]
    have : 1 ≤ rexp (1 / 2) := Real.one_le_exp (by norm_num)
    have : U ≤ T ^ 3 := by nlinarith
    nlinarith [pow_pos hT0 3])
  have hU2' : U ^ 2 / (4 * q * T ^ 3) ≤ 0.001545 * T := by
    rw [div_le_iff₀ (by positivity)]
    have : U ^ 2 ≤ (0.0786 * T ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hU2 2
    nlinarith [pow_pos hT0 4]
  have he : 1 / rexp 1 ≤ 1 := by rw [div_le_one (Real.exp_pos 1)]; exact Real.one_le_exp (by norm_num)
  calc _ ≤ 15.8 * (0.001545 * T * (1 / 2 + 3 * (0.0298 * √T)) + 1) := by gcongr
    _ ≤ 0.0001 * (T ^ 2 * √T) := by
        have : 0 < T * √T := by positivity
        nlinarith

theorem muBound_nonneg_v2 (U : ℝ) {q : ℕ} (hq : 1 ≤ q) : 0 ≤ muBound U q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold muBound
  split_ifs with h
  · refine le_min zero_le_one (div_nonneg (by positivity) (Real.log_nonneg ?_))
    rw [le_div_iff₀ (by positivity)]
    linarith
  · exact zero_le_one

theorem typeI1_le_v2 [Fact TernaryGoldbach.RamareMoebius] {α x δ Q₀ U : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q₀)
    (hU : √3 ≤ U) (hUx : U ≤ min (x / 4) (x / rexp 1)) (hUQ : U ≤ Q₀ / 2) :
    ‖typeILog α x U‖ ≤
      x / (2 * q) * minInv c₀ (π * δ) *
          ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q) +
        x / (2 * q) * logFourierBound δ * muBound U q +
        c₀ * (1 / 2 - 2 / π ^ 2) * (U ^ 2 / (4 * q * x) * Real.log (rexp (1 / 2) * x / U) +
          1 / rexp 1) +
        bound_4_41 x q U :=
  typeI1_le (fun hq hqx => TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_log hq hqx)
    h hU hUx hUQ

set_option maxHeartbeats 1600000 in
variable [Fact TernaryGoldbach.RamareMoebius] in
/-- **[H, (6.56)], our version**: for `q ≤ x^{1/3}/6`, at the parameters of (6.49),
`|S_{I,1}| ≤ 3.8 · 2x/(δ₀φ(q)) + (log t + 2.96) · 2x/t + 0.014 x^{5/6}`, `t = δ₀q` (with the
elementary (2.23); [H]'s `1.00303` would give `1.63`). -/
theorem typeI1_first {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeILog α (T ^ 3) (U1 T (delta0 δ * q))‖ ≤
      3.8 * (2 * T ^ 3 / (delta0 δ * Nat.totient q)) +
        (Real.log (delta0 δ * q) + 2.96) * (2 * T ^ 3 / (delta0 δ * q)) + 0.014 * (T ^ 2 * √T) := by
  obtain ⟨hδq, ht2, htT⟩ := first_choice_t hT h hqT
  have hq : 1 ≤ q := h.1
  set t := delta0 δ * q with ht
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsT := sqrt_ge_2449 hT
  have hU := U1_ge hT ht0 htT
  have hUle := U1_le (T := T) ht0
  have hU2 : (U1 T t : ℝ) ≤ 0.0786 * T ^ 2 := by
    refine hUle.trans ?_
    have h1 : √2 ≤ √t := Real.sqrt_le_sqrt ht2
    have h2 : 1.4142 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ T ^ 2 := by positivity
    nlinarith
  have hU1 : (1 : ℝ) ≤ U1 T t := le_trans (by nlinarith) hU
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hle := typeI1_le_v2 h (U := U1 T t)
    (by
      have : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith [show (2 : ℝ) ≤ U1 T t from le_trans (by nlinarith) hU])
    (by
      refine le_min ?_ ?_
      · rw [le_div_iff₀ (by norm_num)]; nlinarith [pow_pos hT0 2]
      · rw [le_div_iff₀ (Real.exp_pos 1)]
        have : rexp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
        nlinarith [pow_pos hT0 2])
    (by nlinarith)
  refine hle.trans ?_
  have hm0 : 0 ≤ minInv c₀ (π * δ) := by
    unfold minInv; split_ifs
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by norm_num [c₀]) (sq_nonneg _))
  have hx0 : (0 : ℝ) ≤ T ^ 3 := by positivity
  have hmu := muBound_le_one (U1 T t : ℝ) q
  have hmu0 := muBound_nonneg_v2 (U1 T t : ℝ) hq
  have hρ : (0 : ℝ) ≤ 2 * q / Nat.totient (2 * q) := by positivity
  -- `log(x/U) μ ≤ 2.8ρ + 2 log t + 2.63`.
  have hLμ : Real.log (T ^ 3 / U1 T t) * muBound (U1 T t) q ≤
      2.8 * (2 * q / Nat.totient (2 * q)) + (2 * Real.log t + 2.63) := by
    rw [mul_comm]
    refine (muBound_mul_le hq (by linarith) (Real.log_nonneg ?_)).trans ?_
    · rw [le_div_iff₀ (by linarith)]; nlinarith [pow_pos hT0 2]
    · have hqt : 2 * (q : ℝ) ≤ t := by rw [ht]; nlinarith [delta0_ge δ]
      have := log_xq_U_le hT ht2 htT hq hqt
      have : max (Real.log (T ^ 3 / U1 T t) - Real.log (U1 T t / (2 * q ^ 2))) 0 ≤
          2 * Real.log t + 2.63 := max_le this (by linarith)
      linarith
  have h1 : T ^ 3 / (2 * q) * minInv c₀ (π * δ) *
      ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (T ^ 3 / U1 T t) * muBound (U1 T t) q) ≤
      3.8 * (2 * T ^ 3 / (delta0 δ * Nat.totient q)) + (2 * Real.log t + 5.30) * (T ^ 3 / t) := by
    have hA := xphi_le (x := T ^ 3) (δ := δ) hx0 hq
    have hB := xq_le (x := T ^ 3) (δ := δ) hx0 hq
    rw [← ht] at hB
    have hc0 : 0 ≤ T ^ 3 / (2 * q) * minInv c₀ (π * δ) := by positivity
    calc _ ≤ T ^ 3 / (2 * q) * minInv c₀ (π * δ) *
          (3.8 * (2 * q / Nat.totient (2 * q)) + (2 * Real.log t + 5.30)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 3.8 * (T ^ 3 / (2 * q) * minInv c₀ (π * δ) * (2 * q / Nat.totient (2 * q))) +
          (2 * Real.log t + 5.30) * (T ^ 3 / (2 * q) * minInv c₀ (π * δ)) := by ring
      _ ≤ _ := by gcongr
  have h2 : T ^ 3 / (2 * q) * logFourierBound δ * muBound (U1 T t) q ≤ 0.6138 * (T ^ 3 / t) := by
    have hF := logFB_le_delta0 δ
    have hF0 : 0 ≤ logFourierBound δ := by
      unfold logFourierBound
      have : 0 ≤ 2 - Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith
      split_ifs
      · exact this
      · exact le_min this (by positivity)
    have hd := delta0_ge δ
    calc T ^ 3 / (2 * q) * logFourierBound δ * muBound (U1 T t) q
        ≤ T ^ 3 / (2 * q) * (0.6138 * (2 / delta0 δ)) * 1 := by gcongr
      _ = 0.6138 * (T ^ 3 / t) := by rw [ht]; field_simp
  have h3 := typeI1_c0_term_le hT hq hU1 hU2
  have h4 := bound_4_41_first hT hq hqT hU hU2
  have e : (Real.log t + 2.96) * (2 * T ^ 3 / t) =
      (2 * Real.log t + 5.30) * (T ^ 3 / t) + 0.6138 * (T ^ 3 / t) + 0.0062 * (T ^ 3 / t) := by
    field_simp; ring
  have : 0 ≤ T ^ 3 / t := by positivity
  rw [e]
  linarith

end TernaryGoldbach.MinorArcs


