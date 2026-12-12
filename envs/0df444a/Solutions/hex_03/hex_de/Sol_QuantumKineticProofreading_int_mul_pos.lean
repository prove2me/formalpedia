-- Prove2me | solution 1 for QuantumKineticProofreading.int_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:33:49.124807+00:00
-- url     : https://prove2.me/submissions/a79074cc-d029-4a3d-9554-5609ab5847f4

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
