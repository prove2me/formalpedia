-- Prove2me | solution 1 for CoadjointFlagSync.real_flag_c5_multiplicity_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:51:50.205589+00:00
-- url     : https://prove2.me/submissions/b02bf7cc-13ce-42d1-aa8a-a4712de6a9a4

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D : Int) (hD : 0 < D) :
    0 < 5 * (D * D) ∧ 0 < 3 * (D * D) := by
  have := mul_pos hD hD
  constructor <;> omega
