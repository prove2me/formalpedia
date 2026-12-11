-- Prove2me | solution 1 for FeigeMatrix.traceless_frob_ceiling_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:28:28.60103+00:00
-- url     : https://prove2.me/submissions/285d30b3-a042-4692-9415-8e62b1e3bded

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (d : Nat) :
    (d - 1) * (d * (d - 1)) = d * ((d - 1) * (d - 1)) := by
  rw [← Nat.mul_assoc (d - 1) d (d - 1), Nat.mul_comm (d - 1) d, Nat.mul_assoc d (d - 1) (d - 1)]
