-- Prove2me | Definitions.hex_87.hex_13.Def_TG30g3bc
-- name    : TG30g3bc
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:17:11.728795+00:00
-- url     : https://prove2.me/theorems/871346cd-0138-58f0-b484-92df72e30637
-- title:
--   Type I port chunk TG30g3bc
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG30g3bc
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_43.hex_02.Def_TG30g4a5
import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

-- ---------- inlined helpers (TG17-free; avoid redefining symbols already in TG30g4a3) ----------

/-- `2√(c₀c)/π ≤ 3.6014 √c`. -/
theorem g4_two_sqrt_c0_mul_le {c : ℝ} (_hc : 0 ≤ c) : 2 * √(c₀ * c) / π ≤ 3.6014 * √c := by
  obtain ⟨hc0a, hc0b⟩ := g4_sqrt_c₀_bounds
  have hpi := Real.pi_gt_d6
  rw [Real.sqrt_mul (by norm_num [c₀]) c, div_le_iff₀ (by linarith)]
  have hs := Real.sqrt_nonneg c
  have : 3.6014 * √c * 3.141592 ≤ 3.6014 * √c * π := mul_le_mul_of_nonneg_left hpi.le (by positivity)
  nlinarith

theorem D2_facts {T : ℝ} (hT : 6e6 ≤ T) :
    408.32 * T ^ 2 ≤ (U2 T : ℝ) * V2 T ∧ (U2 T : ℝ) * V2 T ≤ 408.3334 * T ^ 2 ∧
      Real.log ((U2 T : ℝ) * V2 T) ≤ 2 * Real.log T + 6.0122 := by
  have hT0 : 0 < T := by linarith
  have hU := U2_le hT0
  have hU' := U2_ge' hT
  have hV := V2_le hT0
  have hV' := V2_ge' hT
  have hV0 : (0 : ℝ) < V2 T := by linarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have h1 : (U2 T : ℝ) * V2 T ≤ 408.3334 * T ^ 2 := by nlinarith
  have := Real.log_le_log (by nlinarith) h1
  rw [Real.log_mul (show (408.3334 : ℝ) ≠ 0 by norm_num) (show T ^ 2 ≠ 0 by positivity),
    Real.log_pow] at this
  have h2 := log_le_num (z := 408.3334) 6 0.0122 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at h2; push_cast at this; linarith

theorem c1_second {T : ℝ} (hT : 6e6 ≤ T) :
    2 * √(c₀ * (1 + eta2'L1 / (T ^ 3 / ((U2 T : ℝ) * V2 T)))) / π ≤ 3.6021 := by
  have hT0 : 0 < T := by linarith
  obtain ⟨hD1, hD2, -⟩ := D2_facts hT
  have hη := g4_eta2'L1_le
  have hη0 := eta2'L1_pos
  have hD0 : (0 : ℝ) < (U2 T : ℝ) * V2 T := by nlinarith
  have hc : eta2'L1 / (T ^ 3 / ((U2 T : ℝ) * V2 T)) ≤ 0.000378 := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have : eta2'L1 * ((U2 T : ℝ) * V2 T) ≤ 5.5452 * (408.3334 * T ^ 2) :=
      mul_le_mul hη hD2 hD0.le (by norm_num)
    have : T ^ 3 = T * T ^ 2 := by ring
    nlinarith [pow_pos hT0 2]
  have hc0 : 0 ≤ eta2'L1 / (T ^ 3 / ((U2 T : ℝ) * V2 T)) := by positivity
  refine (g4_two_sqrt_c0_mul_le (by linarith)).trans ?_
  have : √(1 + eta2'L1 / (T ^ 3 / ((U2 T : ℝ) * V2 T))) ≤ 1.000189 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  nlinarith

theorem c1_second' {T : ℝ} (hT : 6e6 ≤ T) :
    1 + eta2'L1 / (T ^ 3 / ((U2 T : ℝ) * V2 T)) ≤ 1.000378 := by
  have hT0 : 0 < T := by linarith
  obtain ⟨hD1, hD2, -⟩ := D2_facts hT
  have hη := g4_eta2'L1_le
  have hη0 := eta2'L1_pos
  have hD0 : (0 : ℝ) < (U2 T : ℝ) * V2 T := by nlinarith
  have hc : eta2'L1 / (T ^ 3 / ((U2 T : ℝ) * V2 T)) ≤ 0.000378 := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have : eta2'L1 * ((U2 T : ℝ) * V2 T) ≤ 5.5452 * (408.3334 * T ^ 2) :=
      mul_le_mul hη hD2 hD0.le (by norm_num)
    have : T ^ 3 = T * T ^ 2 := by ring
    nlinarith [pow_pos hT0 2]
  linarith

/-- `y log(C/y) ≤ Y log(C/Y)` for `0 < y ≤ Y ≤ C/e`. -/
theorem mul_log_div_mono {y Y C : ℝ} (hy : 0 < y) (hyY : y ≤ Y) (hYC : Y * rexp 1 ≤ C) :
    y * Real.log (C / y) ≤ Y * Real.log (C / Y) := by
  have hY : 0 < Y := by linarith
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hYC
  have h1 : 1 ≤ Real.log (C / Y) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hY]; linarith
  have h2 : Real.log (Y / y) ≤ Y / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have e : Real.log (C / y) = Real.log (C / Y) + Real.log (Y / y) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  rw [e]
  have h3 : y * Real.log (Y / y) ≤ Y - y := by
    have := mul_le_mul_of_nonneg_left h2 hy.le
    rw [mul_sub, mul_div_cancel₀ _ hy.ne', mul_one] at this; exact this
  nlinarith

theorem g4_logPlus_le_log {y : ℝ} (hy : 1 ≤ y) : logPlus y = Real.log y := by
  unfold logPlus
  rw [max_eq_left]
  have : 0 ≤ Real.log y := Real.log_nonneg hy
  linarith

set_option maxHeartbeats 8000000 in
/-- (4.52) at the second parameters (`ε = 0.01`, `|δ| ≥ 1/2c₂`). -/
theorem b452_second {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hc : SecondCase T δ q) (hδ : 1 / (2 * c₂) ≤ |δ|) :
    bound_4_52 (T ^ 3) δ q (U2 T) (V2 T) (Q2 T) 0.01 ≤
      (3179.7 * Real.log T + 8455.3) * T ^ 2 := by
  have hT0 : 0 < T := by linarith
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  have hL0 : 0 ≤ L := by linarith
  have hsT := g4_sqrt_ge_2449 hT
  have hq1 := h.1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqQ : (q : ℝ) ≤ T ^ 2 / 349 := h.2.2.2.2
  have hq349 : (q : ℝ) * 349 ≤ T ^ 2 := by rwa [le_div_iff₀ (by norm_num)] at hqQ
  obtain ⟨hD1, hD2, hlD⟩ := D2_facts hT
  have hA := c1_second hT
  have hc1 := c1_second' hT
  obtain ⟨hc2a, hc2b⟩ := g4_c₂_bounds
  have hpi := Real.pi_gt_d4
  have he := Real.exp_one_lt_d9
  have hδ0 : 0 < |δ| := lt_of_lt_of_le (by positivity) hδ
  -- `y = x/|δ|q ∈ [T²/349, 8.064 T²]`.
  have hy_lo : T ^ 2 / 349 ≤ T ^ 3 / (|δ| * q) := by
    have hδQ := h.2.2.2.1
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < T ^ 3), div_le_div_iff₀ (by positivity)
      (by unfold Q2; positivity), one_mul] at hδQ
    unfold Q2 at hδQ
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pow_pos hT0 2]
  have hy_up : T ^ 3 / (|δ| * q) ≤ 8.064 * T ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    rcases hc with hc | ⟨-, -, hδq⟩
    · have h1 : 1 / (2 * c₂) * (T / 6) ≤ |δ| * q := mul_le_mul hδ hc.le (by positivity) hδ0.le
      have h2 : 1 / (2 * 0.6715) * (T / 6) ≤ 1 / (2 * c₂) * (T / 6) := by
        have hc2_6715 : c₂ ≤ 0.6715 := by linarith
        gcongr
      have : T ^ 3 ≤ 8.064 * T ^ 2 * (1 / (2 * 0.6715) * (T / 6)) := by
        have : T ^ 3 = T * T ^ 2 := by ring
        rw [this]; nlinarith [pow_pos hT0 2]
      nlinarith [pow_pos hT0 2]
    · have : T ^ 3 = T * T ^ 2 := by ring
      rw [this]; nlinarith [pow_pos hT0 2]
  unfold bound_4_52
  simp only []
  set D := (U2 T : ℝ) * V2 T with hDdef
  have hD0 : 0 < D := by nlinarith
  set c₁ := 1 + eta2'L1 / (T ^ 3 / D)
  have hc10 : 1 ≤ c₁ := by
    have : 0 ≤ eta2'L1 / (T ^ 3 / D) := div_nonneg eta2'L1_pos.le (div_nonneg (by positivity) hD0.le)
    show 1 ≤ 1 + eta2'L1 / (T ^ 3 / D); linarith
  set y := T ^ 3 / (|δ| * q) with hydef
  have hy0 : 0 < y := by positivity
  have hlD0 : 0 ≤ Real.log D := Real.log_nonneg (by nlinarith)
  -- `log⁺(2D/y)`.
  have h2Dy1 : 1 ≤ 2 * D / y := by rw [le_div_iff₀ hy0]; nlinarith
  have hlp : logPlus (2 * D / y) = Real.log (2 * D / y) := g4_logPlus_le_log h2Dy1
  have hlp0 : 0 ≤ Real.log (2 * D / y) := Real.log_nonneg h2Dy1
  have hlp1 : Real.log (2 * D / y) ≤ 12.5604 := by
    have h1 : 2 * D / y ≤ 285016.8 := by
      rw [div_le_iff₀ hy0]; nlinarith [sq_nonneg T]
    have h2 : Real.log 285016.8 ≤ 12.5604 := by
      have := log_le_num (z := 285016.8) 12 0.5604 (by norm_num) (by norm_num) (by norm_num [taylor6])
      norm_num at this ⊢; linarith
    exact (Real.log_le_log (by positivity) h1).trans h2
  have hylog : y * Real.log (2 * D / y) ≤ 37.239 * T ^ 2 := by
    have h1 := mul_log_div_mono hy0 hy_up (show 8.064 * T ^ 2 * rexp 1 ≤ 2 * D by nlinarith)
    have h2 : Real.log (2 * D / (8.064 * T ^ 2)) ≤ 4.6179 := by
      have h3 : 2 * D / (8.064 * T ^ 2) ≤ 101.2732 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg T]
      have h4 : Real.log 101.2732 ≤ 4.6179 := by
        have := log_le_num (z := 101.2732) 4 0.6179 (by norm_num) (by norm_num) (by norm_num [taylor6])
        norm_num at this ⊢; linarith
      exact (Real.log_le_log (by positivity) h3).trans h4
    calc y * Real.log (2 * D / y) ≤ 8.064 * T ^ 2 * Real.log (2 * D / (8.064 * T ^ 2)) := h1
      _ ≤ 8.064 * T ^ 2 * 4.6179 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg T]
  -- `Y ≤ y + 1`.
  set Y := min ((⌊y⌋₊ : ℝ) + 1) (2 * D)
  have hY : Y ≤ y + 1 := (min_le_left _ _).trans (by linarith [Nat.floor_le hy0.le])
  have hY0 : 0 ≤ Y := le_min (by positivity) (by positivity)
  -- the bracket.
  have hl5 : Real.log (5 * D) ≤ 2 * L + 7.6217 := by
    rw [Real.log_mul (by norm_num) hD0.ne']
    have := log_le_num (z := 5) 1 0.6095 (by norm_num) (by norm_num) (by norm_num [taylor6])
    norm_num at this; linarith
  have hl50 : 0 ≤ Real.log (5 * D) := Real.log_nonneg (by nlinarith)
  have hs302 : √(3 + 2 * 0.01) ≤ 1.73782 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hbrA : √(3 + 2 * 0.01) * Real.log (5 * D) + 1 / 2 ≤ 3.47564 * L + 13.74549 := by
    have := mul_le_mul hs302 hl5 hl50 (by norm_num); nlinarith
  have hbrA0 : 0 ≤ √(3 + 2 * 0.01) * Real.log (5 * D) + 1 / 2 := by positivity
  have hYbr : Y * (√(3 + 2 * 0.01) * Real.log (5 * D) + 1 / 2 + (2 + Real.log D / 2) *
      logPlus (2 * D / y)) ≤ (65.2667 * L + 297.266) * T ^ 2 + (16.037 * L + 76.63) := by
    rw [hlp]
    have hB : 2 + Real.log D / 2 ≤ L + 5.0061 := by linarith
    have hB0 : 0 ≤ 2 + Real.log D / 2 := by linarith
    have h1 : Y * (√(3 + 2 * 0.01) * Real.log (5 * D) + 1 / 2) ≤
        (8.064 * T ^ 2 + 1) * (3.47564 * L + 13.74549) :=
      mul_le_mul (by linarith) hbrA hbrA0 (by positivity)
    have h2 : Y * Real.log (2 * D / y) ≤ 37.239 * T ^ 2 + 12.5604 := by
      have := mul_le_mul_of_nonneg_right hY hlp0
      nlinarith
    have h3 : Y * ((2 + Real.log D / 2) * Real.log (2 * D / y)) ≤
        (L + 5.0061) * (37.239 * T ^ 2 + 12.5604) := by
      rw [show Y * ((2 + Real.log D / 2) * Real.log (2 * D / y)) =
        (2 + Real.log D / 2) * (Y * Real.log (2 * D / y)) by ring]
      exact mul_le_mul hB h2 (mul_nonneg hY0 hlp0) (by linarith)
    nlinarith [sq_nonneg T, mul_nonneg hL0 (sq_nonneg T)]
  have hYbr0 : 0 ≤ Y * (√(3 + 2 * 0.01) * Real.log (5 * D) + 1 / 2 + (2 + Real.log D / 2) *
      logPlus (2 * D / y)) := by
    have : 0 ≤ logPlus (2 * D / y) := logPlus_nonneg _
    have : 0 ≤ 2 + Real.log D / 2 := by linarith
    positivity
  have hDl : D * Real.log (D / rexp 1) ≤ 408.3334 * T ^ 2 * (2 * L + 5.0122) := by
    have h1 : Real.log (D / rexp 1) = Real.log D - 1 := by
      rw [Real.log_div hD0.ne' (Real.exp_pos 1).ne', Real.log_exp]
    have h2 : 0 ≤ Real.log D - 1 := by
      have : 1 ≤ Real.log D := by rw [Real.le_log_iff_exp_le hD0]; nlinarith
      linarith
    rw [h1]; exact mul_le_mul hD2 (by linarith) h2 (by positivity)
  have hDl0 : 0 ≤ D * Real.log (D / rexp 1) := by
    have : 0 ≤ Real.log (D / rexp 1) := Real.log_nonneg (by rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith)
    positivity
  have tA : 2 * √(c₀ * c₁) / π * (D * Real.log (D / rexp 1) + (1 + 0.01) * Y *
      (√(3 + 2 * 0.01) * Real.log (5 * D) + 1 / 2 + (2 + Real.log D / 2) * logPlus (2 * D / y))) ≤
      (3179.2 * L + 8454.0) * T ^ 2 := by
    have h1 : D * Real.log (D / rexp 1) + (1 + 0.01) * Y *
        (√(3 + 2 * 0.01) * Real.log (5 * D) + 1 / 2 + (2 + Real.log D / 2) * logPlus (2 * D / y)) ≤
        408.3334 * T ^ 2 * (2 * L + 5.0122) + 1.01 * ((65.2667 * L + 297.266) * T ^ 2 +
          (16.037 * L + 76.63)) := by nlinarith
    have h0 : 0 ≤ D * Real.log (D / rexp 1) + (1 + 0.01) * Y *
        (√(3 + 2 * 0.01) * Real.log (5 * D) + 1 / 2 + (2 + Real.log D / 2) * logPlus (2 * D / y)) := by
      nlinarith
    have h2 := mul_le_mul hA h1 h0 (by norm_num)
    have h3 : 1.01 * (16.037 * L + 76.63) ≤ 0.001 * L * T ^ 2 + 0.001 * T ^ 2 := by
      have hT2 : 3.6e13 ≤ T ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hT2 hL0]
    nlinarith [sq_nonneg T, mul_nonneg hL0 (sq_nonneg T)]
  -- the `x/Q₀` term.
  have tB : 3 * c₁ / 2 * (2 * Real.log (5 * D) + (1 + 0.01) / 0.01 * Real.log D *
      logPlus (2 * D / y)) * (T ^ 3 / Q2 T) ≤ (0.2219 * L + 0.6671) * T ^ 2 := by
    have hxQ : T ^ 3 / Q2 T = 349 * T := by unfold Q2; field_simp
    rw [hxQ, hlp]
    have h1 : 2 * Real.log (5 * D) + (1 + 0.01) / 0.01 * Real.log D * Real.log (2 * D / y) ≤
        2 * (2 * L + 7.6217) + 101 * (2 * L + 6.0122) * 12.5604 := by
      have : Real.log D * Real.log (2 * D / y) ≤ (2 * L + 6.0122) * 12.5604 :=
        mul_le_mul hlD hlp1 hlp0 (by linarith)
      norm_num; nlinarith
    have h0 : 0 ≤ 2 * Real.log (5 * D) + (1 + 0.01) / 0.01 * Real.log D * Real.log (2 * D / y) := by
      positivity
    calc 3 * c₁ / 2 * (2 * Real.log (5 * D) + (1 + 0.01) / 0.01 * Real.log D * Real.log (2 * D / y)) *
          (349 * T)
        ≤ 3 * 1.000378 / 2 * (2 * (2 * L + 7.6217) + 101 * (2 * L + 6.0122) * 12.5604) * (349 * T) := by
          gcongr
      _ ≤ _ := by nlinarith [sq_nonneg T, mul_nonneg hL0 (sq_nonneg T)]
  -- the last term.
  have tC : 35 * c₀ * c₂ / (3 * π ^ 2) * q * Real.log D ≤ (0.1446 * L + 0.4346) * T ^ 2 := by
    have hk : 35 * c₀ * c₂ / (3 * π ^ 2) ≤ 25.22 := by
      have : c₀ = 32 := rfl
      rw [this, div_le_iff₀ (by positivity)]; nlinarith
    calc 35 * c₀ * c₂ / (3 * π ^ 2) * q * Real.log D ≤ 25.22 * (T ^ 2 / 349) * (2 * L + 6.0122) := by
          have : (0 : ℝ) < c₀ := by norm_num [c₀]
          gcongr
      _ ≤ _ := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
          nlinarith [sq_nonneg T, mul_nonneg hL0 (sq_nonneg T)]
  linarith [mul_nonneg hL0 (sq_nonneg T), sq_nonneg T]

end TernaryGoldbach.MinorArcs


