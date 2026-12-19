-- Prove2me | solution 1 for AutobidInapprox.incumbent_item_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:57:46.659963+00:00
-- url     : https://prove2.me/submissions/47a60b3f-f49a-4ce7-b18d-424a293550d4

import Mathlib

theorem solution (ε M x : ℝ) (h : Prop) [Decidable h] (hε : 0 ≤ ε)
    (hM : 1 + ε ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hhigh : h → x ≤ 2 * ε) (hlow : ¬ h → x = 1) :
    (1 - x) * 1 + x * ((1 + ε) / M) ≤ (if h then 1 else 0) + (1 + ε) / M ∧
    (1 - 2 * ε) * (if h then 1 else 0) ≤ (1 - x) * 1 + x * ((1 + ε) / M) := by
  have hMpos : 0 < M := by linarith
  have hq0 : 0 ≤ (1 + ε) / M := div_nonneg (by linarith) hMpos.le
  have hq1 : (1 + ε) / M ≤ 1 := by rw [div_le_one hMpos]; exact hM
  have hxq : x * ((1 + ε) / M) ≤ (1 + ε) / M := by nlinarith
  have hxq0 : 0 ≤ x * ((1 + ε) / M) := mul_nonneg hx0 hq0
  by_cases hh : h
  · simp only [if_pos hh]
    have := hhigh hh
    constructor <;> nlinarith
  · simp only [if_neg hh]
    have := hlow hh
    subst this
    constructor <;> nlinarith
