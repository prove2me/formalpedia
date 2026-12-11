-- Prove2me | solution 1 for FeigeMatrix.qubit_caratheodory_ceiling_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:28:45.406731+00:00
-- url     : https://prove2.me/submissions/01f82616-9e92-4024-b65f-815a40f8bbdb

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (n : Nat) :
    (2 - 1) * (2 - 1) * Nat.min n (2 * 2 - 1) = Nat.min n 3 := by
  simp
