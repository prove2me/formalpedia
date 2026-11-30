-- Prove2me | solution 1 for ColomboGeneralK2.continuous_matrix_det
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:22:02.144435+00:00
-- url     : https://prove2.me/submissions/627539db-ce57-4dd0-907a-ef09f74c859e

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(n : Nat) :
    Continuous (fun A : Matrix (Fin n) (Fin n) Real ↦ A.det) := by
  exact continuous_id.matrix_det
