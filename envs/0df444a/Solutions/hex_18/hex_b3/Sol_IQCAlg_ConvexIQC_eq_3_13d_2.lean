-- Prove2me | solution 2 for IQCAlg.ConvexIQC.eq_3_13d
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:50.634947+00:00
-- url     : https://prove2.me/submissions/2ff6903c-191d-4e1e-a913-83be6b8d8cf6

import Mathlib
import Theorems.hex_1d.hex_34.Thm_IQCAlg_ConvexIQC_lemma_10

set_option autoImplicit false
open scoped InnerProductSpace
open IQCAlg.ConvexIQC

theorem solution {d : ℕ} (f : E d → ℝ) (m L : ℝ) (hf : InSmL f m L) :
    ∀ x y : E d,
      0 ≤ -2 * m * L * ‖y - x‖ ^ 2
        + 2 * (L + m) * ⟪y - x, gradient f y - gradient f x⟫_ℝ
        - 2 * ‖gradient f y - gradient f x‖ ^ 2 := by
  intro x y
  have hs := IQCAlg.ConvexIQC.lemma_10 f m L hf x 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ : ℕ => y) 0
  simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hs
  dsimp [sTerm, ut, yt] at hs
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm] at hs ⊢
  nlinarith
