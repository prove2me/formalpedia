-- Prove2me | solution 2 for QuantumEpidemiology.T24_proportional_vaccination_safe
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:26:39.472435+00:00
-- url     : https://prove2.me/submissions/07a9b6a8-f17a-4919-9b44-68683a31801f

import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int

open QuantumEpidemiology

theorem solution (R0 pNum pDen : Int)
    (hR : 0 < R0) (hp : 0 < pNum) (_hD : pNum ≤ pDen) :
    R0 * (pDen - pNum) < R0 * pDen := by
  have h := mul_pos_int hR hp
  rw [Int.mul_sub]
  omega
