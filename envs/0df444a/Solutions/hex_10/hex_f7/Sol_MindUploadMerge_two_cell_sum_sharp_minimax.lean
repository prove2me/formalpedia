-- Prove2me | solution 1 for MindUploadMerge.two_cell_sum_sharp_minimax
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:19:52.62048+00:00
-- url     : https://prove2.me/submissions/ec73f7d7-56f1-4faf-b8b7-4d32acc2560a

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace MindUploadMerge

theorem two_cell_sum_sharp_minimax
    (B s u v : ℝ) (hs : 0 ≤ s) (hsB : s ≤ 2*B) :
    let E := |u-v| * (min s (2*B-s) / 2)
    (∀ x y : ℝ, 0 ≤ x → x ≤ B → 0 ≤ y → y ≤ B → x+y=s →
        |u*x+v*y-(u+v)*s/2| ≤ E) ∧
    (∀ c : ℝ, ∃ x y : ℝ, 0 ≤ x ∧ x ≤ B ∧ 0 ≤ y ∧ y ≤ B ∧ x+y=s ∧
        E ≤ |u*x+v*y-c|) := by
  intro E
  have hm0 : 0 ≤ min s (2*B-s) := le_min hs (by linarith)
  have hm1 : min s (2*B-s) ≤ s := min_le_left _ _
  have hm2 : min s (2*B-s) ≤ 2*B-s := min_le_right _ _
  constructor
  · intro x y hx hxB hy hyB hxy
    have hyx : y = s - x := by linarith
    have e : u*x+v*y-(u+v)*s/2 = (u-v)*(x - s/2) := by rw [hyx]; ring
    show |u*x+v*y-(u+v)*s/2| ≤ |u-v| * (min s (2*B-s) / 2)
    rw [e, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    have h1 := le_min (show 2*x - s ≤ s by linarith) (show 2*x - s ≤ 2*B - s by linarith)
    have h2 := le_min (show s - 2*x ≤ s by linarith) (show s - 2*x ≤ 2*B - s by linarith)
    constructor <;> linarith
  · intro c
    set m := min s (2*B-s) with hm
    have hE : E = |(u-v)*m/2| := by
      show |u-v| * (m / 2) = |(u-v)*m/2|
      rw [mul_div_assoc, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ m/2)]
    have key : |2*((u-v)*m/2)| ≤ |u*((s+m)/2)+v*((s-m)/2)-c| + |u*((s-m)/2)+v*((s+m)/2)-c| := by
      have : 2*((u-v)*m/2) = (u*((s+m)/2)+v*((s-m)/2)-c) - (u*((s-m)/2)+v*((s+m)/2)-c) := by ring
      rw [this]; exact abs_sub _ _
    rw [abs_mul, abs_two] at key
    by_cases h : |(u-v)*m/2| ≤ |u*((s+m)/2)+v*((s-m)/2)-c|
    · refine ⟨(s+m)/2, (s-m)/2, by linarith, by linarith, by linarith, by linarith, by ring, ?_⟩
      rw [hE]; exact h
    · refine ⟨(s-m)/2, (s+m)/2, by linarith, by linarith, by linarith, by linarith, by ring, ?_⟩
      rw [hE]; push_neg at h; linarith
end MindUploadMerge

open MindUploadMerge in
theorem solution
    (B s u v : ℝ) (hs : 0 ≤ s) (hsB : s ≤ 2*B) :
    let E := |u-v| * (min s (2*B-s) / 2)
    (∀ x y : ℝ, 0 ≤ x → x ≤ B → 0 ≤ y → y ≤ B → x+y=s →
        |u*x+v*y-(u+v)*s/2| ≤ E) ∧
    (∀ c : ℝ, ∃ x y : ℝ, 0 ≤ x ∧ x ≤ B ∧ 0 ≤ y ∧ y ≤ B ∧ x+y=s ∧
        E ≤ |u*x+v*y-c|) := MindUploadMerge.two_cell_sum_sharp_minimax B s u v hs hsB
