-- Prove2me | solution 1 for QuantumEpidemiology.T24_proportional_vaccination_safe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:23:41.401072+00:00
-- url     : https://prove2.me/submissions/649563c9-ae96-44b6-a665-b2404c1142c3

import Mathlib.Tactic

theorem solution (R0 pNum pDen : Int)
    (hR : 0 < R0) (hp : 0 < pNum) (_hD : pNum ≤ pDen) :
    R0 * (pDen - pNum) < R0 * pDen := by
  have : 0 < R0 * pNum := Int.mul_pos hR hp
  nlinarith
