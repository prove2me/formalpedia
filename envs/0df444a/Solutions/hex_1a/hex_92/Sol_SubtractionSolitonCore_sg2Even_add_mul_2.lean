-- Prove2me | solution 2 for SubtractionSolitonCore.sg2Even_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:53:24.162708+00:00
-- url     : https://prove2.me/submissions/f1565cbf-2a74-48df-8b63-e7859d0059ce

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k n q : Nat) :
    sg2Even k (n + q * (2 * k + 1)) = sg2Even k n := by
  unfold sg2Even
  simp [Nat.add_mul_mod_self_right]
