-- Prove2me | solution 2 for CoadjointFlagSync.real_flag_c5_multiplicity_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:32:53.193043+00:00
-- url     : https://prove2.me/submissions/04e0d1af-0ab9-4b24-ab7a-d1038ef09e84

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D : Int) (hD : 0 < D) :
    0 < 5 * (D * D) ∧ 0 < 3 * (D * D) := by
  have hDD : 0 < D * D := Int.mul_pos hD hD
  exact ⟨by omega, by omega⟩
