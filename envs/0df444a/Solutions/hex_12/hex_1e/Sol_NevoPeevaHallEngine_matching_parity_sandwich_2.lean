-- Prove2me | solution 2 for NevoPeevaHallEngine.matching_parity_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:00:02.247648+00:00
-- url     : https://prove2.me/submissions/27298827-aac1-4748-8e92-986edf584560

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution (n ν : Nat) (μ : Int)
    (hlo : -μ ≤ (n : Int) - 2 * (ν : Int))
    (hhi : (n : Int) - 2 * (ν : Int) ≤ -μ + 1) :
    (ν : Int) = ((n : Int) + μ) / 2 := by
  omega
