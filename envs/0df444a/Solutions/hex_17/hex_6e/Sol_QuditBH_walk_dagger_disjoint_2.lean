-- Prove2me | solution 2 for QuditBH.walk_dagger_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:05:34.99721+00:00
-- url     : https://prove2.me/submissions/bd36cf91-df0f-45c1-96d8-9acc0f71c500

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K : Nat) (hK : 3 <= K) :
    1 % K ≠ (K - 1) % K := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
