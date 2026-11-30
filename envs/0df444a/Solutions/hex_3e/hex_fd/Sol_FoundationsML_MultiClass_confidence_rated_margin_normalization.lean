-- Prove2me | solution 1 for FoundationsML.MultiClass.confidence_rated_margin_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:33:06.674505+00:00
-- url     : https://prove2.me/submissions/c017ef65-ef80-49bf-b3ce-5d29f54e144d

import Mathlib

open Finset in
theorem solution {X : Type*} (T : ℕ) (α : Fin T → ℝ) (h : Fin T → X → ℝ) (B : Fin T → ℝ)
    (hB : ∀ t, 0 < B t) (hb : ∀ t x, |h t x| ≤ B t) (hα : ∃ t, α t ≠ 0) :
    ∃ (c : ℝ) (β : Fin T → ℝ) (g : Fin T → X → ℝ), 0 < c ∧ (∀ t, 0 ≤ β t ∧ β t ≤ 1) ∧
      ∑ t, β t = 1 ∧ (∀ t x, |g t x| ≤ 1) ∧
      (∀ t, ∃ s : ℝ, s ≠ 0 ∧ ∀ x, g t x = s * h t x) ∧
      (∀ x, ∑ t, β t * g t x = c * ∑ t, α t * h t x) ∧
      (∀ x, |∑ t, β t * g t x| ≤ 1) := by
  set Z := ∑ t, |α t| * B t with hZ
  have hZpos : 0 < Z := by
    obtain ⟨t0, ht0⟩ := hα
    exact sum_pos' (fun t _ => mul_nonneg (abs_nonneg _) (hB t).le)
      ⟨t0, mem_univ _, mul_pos (abs_pos.2 ht0) (hB t0)⟩
  set sg : Fin T → ℝ := fun t => if 0 ≤ α t then 1 else -1 with hsg
  have hsg_abs : ∀ t, |sg t| = 1 := fun t => by simp only [hsg]; split_ifs <;> simp
  have hsg_mul : ∀ t, |α t| * sg t = α t := fun t => by
    simp only [hsg]; split_ifs with h0
    · rw [abs_of_nonneg h0, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h0)]; ring
  set β : Fin T → ℝ := fun t => |α t| * B t / Z with hβ
  set g : Fin T → X → ℝ := fun t x => sg t / B t * h t x with hg
  have hβ0 : ∀ t, 0 ≤ β t := fun t => div_nonneg (mul_nonneg (abs_nonneg _) (hB t).le) hZpos.le
  have hβ1 : ∑ t, β t = 1 := by
    simp only [hβ, ← sum_div]; exact div_self hZpos.ne'
  have hg1 : ∀ t x, |g t x| ≤ 1 := fun t x => by
    simp only [hg]
    rw [abs_mul, abs_div, hsg_abs, abs_of_pos (hB t), one_div_mul_eq_div,
      div_le_one (hB t)]
    exact hb t x
  have hlin : ∀ x, ∑ t, β t * g t x = (1 / Z) * ∑ t, α t * h t x := by
    intro x
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [hβ, hg]
    have := (hB t).ne'
    rw [show α t * h t x = |α t| * sg t * h t x by rw [hsg_mul]]
    field_simp
  refine ⟨1 / Z, β, g, by positivity, fun t => ⟨hβ0 t, ?_⟩, hβ1, hg1, fun t => ?_, hlin, ?_⟩
  · calc β t ≤ ∑ s, β s := single_le_sum (fun s _ => hβ0 s) (mem_univ t)
      _ = 1 := hβ1
  · refine ⟨sg t / B t, ?_, fun x => rfl⟩
    apply div_ne_zero _ (hB t).ne'
    intro h0; have := hsg_abs t; rw [h0, abs_zero] at this; norm_num at this
  · intro x
    calc |∑ t, β t * g t x| ≤ ∑ t, |β t * g t x| := abs_sum_le_sum_abs _ _
      _ = ∑ t, β t * |g t x| := sum_congr rfl fun t _ => by rw [abs_mul, abs_of_nonneg (hβ0 t)]
      _ ≤ ∑ t, β t * 1 := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hg1 t x) (hβ0 t)
      _ = 1 := by simp [hβ1]
