-- Prove2me | solution 2 for HeisenbergDavenport.two_mul_inv2_mod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:02:59.914673+00:00
-- url     : https://prove2.me/submissions/7a907248-5a88-4ea3-b863-8d6c98f73b00

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) : (2 * inv2 k) % pInt k = 1 % pInt k := by
  unfold inv2 pInt
  have h : (2 * ((k : Int) + 1)) = (2 * (k : Int) + 1) + 1 := by omega
  rw [h, Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod]
