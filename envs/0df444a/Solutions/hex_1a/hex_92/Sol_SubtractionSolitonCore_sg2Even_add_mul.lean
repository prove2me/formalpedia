-- Prove2me | solution 1 for SubtractionSolitonCore.sg2Even_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:51:06.139368+00:00
-- url     : https://prove2.me/submissions/becb2b26-ba89-4ac8-8884-96a39ec3fa9d

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k n q : Nat) :
    sg2Even k (n + q * (2 * k + 1)) = sg2Even k n := by
  unfold sg2Even
  simp [Nat.add_mul_mod_self_right]
