-- Prove2me | solution 1 for BesselRatioRiccatiV3.cert_turan_baricz_half_order_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:31:26.737651+00:00
-- url     : https://prove2.me/submissions/65f036f0-661d-4f6c-bddd-3d8291c0bcbe

import Mathlib.Tactic.NormNum
theorem solution :
    let derivNum : Int := 2 * 2 * 2 * 2 - (2 * 1 + 2) * 1 * 1 * 2 - 2 * 2 * 1 * 1
    let turanNum : Int := 2 * 2 * 2 * 2 - 2 * 1 * 1 * 1 * 2 - 2 * 2 * 1 * 1
    derivNum = 4 ∧ turanNum = 8 ∧ turanNum = derivNum + 2 * 1 * 1 * 2 := by decide
