-- Prove2me | solution 1 for HeisenbergDavenport.two_mul_inv2_mod
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:01:42.265622+00:00
-- url     : https://prove2.me/submissions/791b6705-7929-4464-8a1d-99c5ad20cc5a

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) : (2 * inv2 k) % pInt k = 1 % pInt k := by
  have h : 2 * inv2 k = 1 + pInt k := by
    unfold inv2 pInt; omega
  rw [h, Int.add_emod_right]
