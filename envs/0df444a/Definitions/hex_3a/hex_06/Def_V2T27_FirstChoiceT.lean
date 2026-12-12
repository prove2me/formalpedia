-- Prove2me | Definitions.hex_3a.hex_06.Def_V2T27_FirstChoiceT
-- name    : V2T27_FirstChoiceT
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T01:10:53.26921+00:00
-- url     : https://prove2.me/theorems/3a067722-2daf-5933-a337-ace0efac508e
-- title:
--   V2T27_FirstChoiceT
-- statement:
--   [H] first_choice_t: |d|q <= 4T/3, 2 <= d0 q <= T/3

import Mathlib
import Definitions.hex_f1.hex_47.Def_TGRZ_TG10_TypeI
import Definitions.hex_d5.hex_0b.Def_TGRZ_TG17_FCParams

set_option maxRecDepth 4000000

open Real

namespace TernaryGoldbach.MinorArcs

theorem delta0_ge (δ : ℝ) : 2 ≤ delta0 δ := le_max_left _ _

theorem two_le_log_four_mul {t : ℝ} (ht : 2 ≤ t) : 2 ≤ Real.log (4 * t) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h := Real.exp_one_lt_d9
  calc rexp 2 = rexp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 2
    _ ≤ 4 * t := by nlinarith

theorem two_le_logL {T t : ℝ} (ht : 0 < t) (htT : t ≤ T / 3) :
    2 ≤ Real.log (9 * T / (2.004 * t)) := by
  have hT : 0 < T := by linarith
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h := Real.exp_one_lt_d9
  have : rexp 2 ≤ 7.39 := by
    calc rexp 2 = rexp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 2
      _ ≤ 7.39 := by norm_num
  refine this.trans ?_
  rw [le_div_iff₀ (by positivity)]; nlinarith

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

end TernaryGoldbach.MinorArcs


