-- Prove2me | solution 1 for ColomboGeneralK2.Odd.boehm_E2_algB
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:21:30.278926+00:00
-- url     : https://prove2.me/submissions/7facc722-1ff2-478f-a589-a3597a8574d6

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(A B C D τ x : ℝ) (hCA : C - A ≠ 0) (hCB : C - B ≠ 0) (hDB : D - B ≠ 0) :
    (x - A) / (C - A) * ((C - τ) / (C - B)) + (D - x) / (D - B) * ((τ - B) / (C - B)) =
      (τ - A) / (C - A) * ((C - x) / (C - B)) + (D - τ) / (D - B) * ((x - B) / (C - B)) := by
  field_simp
  ring
