-- Prove2me | solution 1 for QuditBH.walk_dagger_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:25.397361+00:00
-- url     : https://prove2.me/submissions/5d85a69c-fa1c-4e28-b802-bc38ea37b646

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (K : Nat) (hK : 3 <= K) :
    1 % K ≠ (K - 1) % K := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
