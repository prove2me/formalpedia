-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm25_K2_goldilocks_maximization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:39:40.02323+00:00
-- url     : https://prove2.me/submissions/80ea4c4d-a6cf-4a85-acf2-5a9ada391eb4

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (h d : Int) :
    let D := 32 * (h * h) + 3
    0 < D /\
    (324 - 144 * D * d + 16 * D * D * d * d = (18 - 4 * D * d) * (18 - 4 * D * d)) /\
    (0 <= 324 - 144 * D * d + 16 * D * D * d * d) := by
  intro D
  refine ⟨by simp only [D]; nlinarith [sq_nonneg h], by ring, ?_⟩
  have : 324 - 144 * D * d + 16 * D * D * d * d = (18 - 4 * D * d) * (18 - 4 * D * d) := by ring
  rw [this]; exact mul_self_nonneg _
