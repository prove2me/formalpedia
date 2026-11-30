-- Prove2me | solution 1 for Auto.aux_reductionBracket_two_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:45.413251+00:00
-- url     : https://prove2.me/submissions/36bfbe24-2e69-4d49-b63c-1a6abd9a3789

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(f : Fin 8 → ℝ)
    (h2 : 0 ≤ f 2) (h3 : 0 ≤ f 3) (h4 : 0 ≤ f 4) (h5 : 0 ≤ f 5)
    (h6 : 0 ≤ f 6) (h7 : 0 ≤ f 7) :
    f 0 + f 1 ≤ ∑ slot : Fin 8, f slot := by
  simp only [Fin.sum_univ_eight]
  linarith
