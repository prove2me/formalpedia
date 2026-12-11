-- Prove2me | solution 1 for Airr_9CEV3D.hamming_shift_weight_ge2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:55:31.271907+00:00
-- url     : https://prove2.me/submissions/60c59434-93ec-4c30-a475-de44be29f541

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n q : Nat) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    (0 + 1) % q ≠ 0 ∧ n - 1 ≥ 2 := by
  constructor
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · omega
