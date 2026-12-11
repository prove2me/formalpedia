-- Prove2me | solution 1 for BesselRatioRiccatiV3.cert_extremal_riccati_residuals
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:31:25.803727+00:00
-- url     : https://prove2.me/submissions/60a9445d-03db-46e8-8298-593863a4772c

import Mathlib.Tactic.NormNum
theorem solution :
    (4 * (2 : Int) * 2 * (2 * 1 + 2) * (2 * 1 + 3 * 2) = 512) ∧
    ((2 * 0 + 2 * 1) ^ 2 - (2 * 0 + 1) * (2 * 0 + 3) = (1 : Int) ^ 2) ∧
    ((2 * 1 + 2 * 2) ^ 2 - (2 * 1 + 2) * (2 * 1 + 6) = (2 : Int) ^ 2) ∧
    ((2 * 5 + 2 * 2) ^ 2 - (2 * 5 + 2) * (2 * 5 + 6) = (2 : Int) ^ 2) := by decide
