-- Prove2me | solution 1 for IQCAlg.ConvexIQC.eq_3_13d
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:34.53646+00:00
-- url     : https://prove2.me/submissions/15c9e416-8eba-4096-9d7b-1576b30b28f6

import Mathlib.Tactic.Linarith
import Theorems.hex_1d.hex_34.Thm_IQCAlg_ConvexIQC_lemma_10

set_option autoImplicit false
open scoped InnerProductSpace
open IQCAlg.ConvexIQC

-- Specializes carlok's verified lemma_10, accepted submission
-- d4841b25-2076-4c8e-a22c-decdd334eb2f (public Apache-2.0 contribution).
theorem solution {d : ℕ} (f : E d → ℝ) (m L : ℝ) (hf : InSmL f m L) :
    ∀ x y : E d,
      0 ≤ -2 * m * L * ‖y - x‖ ^ 2
        + 2 * (L + m) * ⟪y - x, gradient f y - gradient f x⟫_ℝ
        - 2 * ‖gradient f y - gradient f x‖ ^ 2 := by
  intro x y
  have hs := IQCAlg.ConvexIQC.lemma_10 f m L hf x 0 1
    (le_refl 0) zero_le_one (le_refl 1) zero_lt_one (fun _ => y) 0
  simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hs
  dsimp only [sTerm, ut, yt] at hs
  generalize hA : y - x = A at hs ⊢
  generalize hB : gradient f y - gradient f x = B at hs ⊢
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at hs
  nlinarith

#print axioms solution
