-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_norm_setIntegral_Icc_le_const
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:42:51.216348+00:00
-- url     : https://prove2.me/submissions/1755639f-c991-4a8b-8e07-4199a4e73fc2

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(F : ℝ → ℂ) (A : ℝ) (hA : ∀ t ∈ Icc (1 : ℝ) 2, ‖F t‖ ≤ A) :
    ‖∫ t : ℝ in Icc (1 : ℝ) 2, F t‖ ≤ A := by
  have hμ : volume (Icc (1 : ℝ) 2) < ⊤ := by simp
  have := norm_setIntegral_le_of_norm_le_const hμ hA
  norm_num at this; exact this
