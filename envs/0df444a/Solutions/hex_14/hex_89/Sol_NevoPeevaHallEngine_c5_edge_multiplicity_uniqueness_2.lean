-- Prove2me | solution 2 for NevoPeevaHallEngine.c5_edge_multiplicity_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:00:30.991618+00:00
-- url     : https://prove2.me/submissions/94048265-e3b7-4283-9e2a-9c2f7868398b

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution (m0 m1 m2 m3 m4 : Nat)
    (hsum : m0 + m1 + m2 + m3 + m4 = 5)
    (h0 : 2 ≤ m4 + m0) (h1 : 2 ≤ m0 + m1) (h2 : 2 ≤ m1 + m2)
    (h3 : 2 ≤ m2 + m3) (h4 : 2 ≤ m3 + m4) :
    m0 = 1 ∧ m1 = 1 ∧ m2 = 1 ∧ m3 = 1 ∧ m4 = 1 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩
