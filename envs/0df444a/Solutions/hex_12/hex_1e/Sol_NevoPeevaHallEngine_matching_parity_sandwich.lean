-- Prove2me | solution 1 for NevoPeevaHallEngine.matching_parity_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:54:07.551563+00:00
-- url     : https://prove2.me/submissions/f20a0aac-f520-4802-89c5-77ea7e769ca2

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution (n ν : Nat) (μ : Int)
    (hlo : -μ ≤ (n : Int) - 2 * (ν : Int))
    (hhi : (n : Int) - 2 * (ν : Int) ≤ -μ + 1) :
    (ν : Int) = ((n : Int) + μ) / 2 := by
  omega
