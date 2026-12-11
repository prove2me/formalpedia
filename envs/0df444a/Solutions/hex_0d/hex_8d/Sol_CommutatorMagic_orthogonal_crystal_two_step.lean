-- Prove2me | solution 1 for CommutatorMagic.orthogonal_crystal_two_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:34:33.966522+00:00
-- url     : https://prove2.me/submissions/8a1e021f-3e1a-4933-9164-b0dea39f051d

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (d j : Nat) (h : 2 * j ≤ d) :
    ((d + 2) + (d - 2 * j)) * ((d + 4) + (d - 2 * j)) =
      4 * (d + 1 - j) * (d + 2 - j) := by
  have h1 : (d + 2) + (d - 2 * j) = 2 * (d + 1 - j) := by omega
  have h2 : (d + 4) + (d - 2 * j) = 2 * (d + 2 - j) := by omega
  rw [h1, h2]
  have h4 : 4 = 2 * 2 := rfl
  rw [h4]
  ac_rfl
