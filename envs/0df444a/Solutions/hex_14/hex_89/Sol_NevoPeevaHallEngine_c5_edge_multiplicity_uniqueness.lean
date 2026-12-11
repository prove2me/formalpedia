-- Prove2me | solution 1 for NevoPeevaHallEngine.c5_edge_multiplicity_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:53:50.112554+00:00
-- url     : https://prove2.me/submissions/dfbe4fdb-7851-466d-83a4-3c5e4dc2d94b

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution (m0 m1 m2 m3 m4 : Nat)
    (hsum : m0 + m1 + m2 + m3 + m4 = 5)
    (h0 : 2 ≤ m4 + m0) (h1 : 2 ≤ m0 + m1) (h2 : 2 ≤ m1 + m2)
    (h3 : 2 ≤ m2 + m3) (h4 : 2 ≤ m3 + m4) :
    m0 = 1 ∧ m1 = 1 ∧ m2 = 1 ∧ m3 = 1 ∧ m4 = 1 := by
  omega
