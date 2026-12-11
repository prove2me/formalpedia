-- Prove2me | solution 1 for SpecialFunctionMonotonicity.agm_one_step_sandwich_and_order4_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:02:04.230926+00:00
-- url     : https://prove2.me/submissions/399383da-44f9-4e09-8525-54f4cb781e03

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open SpecialFunctionMonotonicity

theorem solution (u v : Int) :
    let a1_2 := u ^ 2 + v ^ 2
    let b1_2 := 2 * u * v
    (a1_2 + b1_2) ^ 2 - 4 * a1_2 * b1_2 = (u - v) ^ 4 ∧
    0 ≤ (a1_2 + b1_2) ^ 2 - 4 * a1_2 * b1_2 ∧
    (21 - 20 = 1 ∧ 22 - 21 = 1) := by
  intro a b
  have h : (a + b) ^ 2 - 4 * a * b = (u - v) ^ 4 := by simp only [a, b]; ring
  refine ⟨h, ?_, by omega, by omega⟩
  rw [h]; positivity
