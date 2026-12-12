-- Prove2me | solution 2 for WignerRenyiHermite.t24_hesse_phase120_range
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:30:16.566501+00:00
-- url     : https://prove2.me/submissions/8e28ea6c-f49d-461c-8f72-0f0838007458

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (c : Int) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    16 ≤ 19 + 3 * c ∧ 19 + 3 * c ≤ 22 := by
  have h1 : -3 ≤ 3 * c := by
    have := Int.mul_le_mul_of_nonneg_left hlo (by decide : (0 : Int) ≤ 3)
    exact this
  have h2 : 3 * c ≤ 3 := by
    have := Int.mul_le_mul_of_nonneg_left hhi (by decide : (0 : Int) ≤ 3)
    exact this
  exact ⟨Int.add_le_add_left h1 19, Int.add_le_add_left h2 19⟩
