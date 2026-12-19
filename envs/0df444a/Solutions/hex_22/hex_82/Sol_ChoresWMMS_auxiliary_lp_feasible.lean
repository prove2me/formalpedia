-- Prove2me | solution 1 for ChoresWMMS.auxiliary_lp_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:22:00.378934+00:00
-- url     : https://prove2.me/submissions/33e2fdb7-14d2-4c54-8074-07d39d558f07

import Mathlib

open Finset

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq N]
    (E : N → M → Prop) [∀ i h, Decidable (E i h)] (c : N → M → ℝ) (w : N → ℝ)
    (hw : ∀ i, 0 < w i) (hE : ∀ h, ∃ i, E i h) :
    ∃ (x : N → M → ℝ) (z : ℝ), 0 ≤ z ∧ (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ¬ E i h → x i h = 0) ∧
      (∀ h, ∑ i ∈ univ.filter (fun i => E i h), x i h = 1) ∧
      ∀ i, ∑ h, c i h * x i h ≤ z * w i := by
  choose e he using hE
  set x : N → M → ℝ := fun i h => if i = e h then 1 else 0 with hx
  set L : N → ℝ := fun i => ∑ h, c i h * x i h with hL
  refine ⟨x, ∑ i, |L i| / w i, ?_, ?_, ?_, ?_, ?_⟩
  · exact sum_nonneg (fun i _ => div_nonneg (abs_nonneg _) (hw i).le)
  · intro i h; simp only [hx]; split_ifs <;> norm_num
  · intro i h hn; simp only [hx]; split_ifs with hi
    · exact absurd (hi ▸ he h) hn
    · rfl
  · intro h
    rw [sum_eq_single_of_mem (e h) (by simp [he h])]
    · simp [hx]
    · intro i _ hi; simp [hx, hi]
  · intro i
    have h1 : |L i| / w i ≤ ∑ j, |L j| / w j :=
      single_le_sum (f := fun j => |L j| / w j)
        (fun j _ => div_nonneg (abs_nonneg _) (hw j).le) (mem_univ i)
    have h2 : L i ≤ |L i| / w i * w i := by
      rw [div_mul_cancel₀ _ (hw i).ne']; exact le_abs_self _
    calc ∑ h, c i h * x i h = L i := rfl
      _ ≤ |L i| / w i * w i := h2
      _ ≤ (∑ j, |L j| / w j) * w i := mul_le_mul_of_nonneg_right h1 (hw i).le
