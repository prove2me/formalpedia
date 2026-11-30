-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_1_extreme_no_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:13:13.467799+00:00
-- url     : https://prove2.me/submissions/26cfac99-5b82-47e9-a69b-1bfed18afcb9

import Mathlib

theorem solution {m : ℕ} (S : Set (Fin m → ℝ)) (x p : Fin m → ℝ)
    (hx : x ∈ Set.extremePoints ℝ (convexHull ℝ S)) (hm : x - p ∈ S) (hp : x + p ∈ S) :
    p = 0 := by
  rw [mem_extremePoints] at hx
  obtain ⟨_, hext⟩ := hx
  have hseg : x ∈ openSegment ℝ (x - p) (x + p) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h := hext (x - p) (subset_convexHull ℝ S hm) (x + p) (subset_convexHull ℝ S hp) hseg
  have h1 := h.1
  funext j
  have := congrFun h1 j
  simp only [Pi.sub_apply] at this
  simp only [Pi.zero_apply]
  linarith
