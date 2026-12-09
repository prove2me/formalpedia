-- Prove2me | solution 1 for StabilizerChromaticChasm.odd_two_inv_mod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:49:16.15832+00:00
-- url     : https://prove2.me/submissions/ee6bf1f0-4fd6-4a42-8cc9-b4e8742daac7

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (2 * (m + 1)) % (2 * m + 1) = 1 := by
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)
