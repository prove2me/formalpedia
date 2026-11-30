-- Prove2me | solution 1 for ColomboGeneralK2.Odd.boehm_E2_algC
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:21:42.291137+00:00
-- url     : https://prove2.me/submissions/91d96311-bab8-45af-afc5-6d598a95e930

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(A C τ x : ℝ) (hCA : C - A ≠ 0) (hCτ : C - τ ≠ 0) :
    (x - A) / (C - A) = (τ - A) / (C - A) * ((C - x) / (C - τ)) + (x - τ) / (C - τ) := by
  field_simp
  ring
