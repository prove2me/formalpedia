-- Prove2me | solution 2 for BesselRatioRiccatiV3.cert_extremal_riccati_residuals
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:33:20.850219+00:00
-- url     : https://prove2.me/submissions/d4f6e266-ad59-4297-b50d-c6ca55fa8847

theorem solution :
    -- nu = 1/2 (n=1, q=2): 2n+q = 4, 2n+3q = 8, 4*q^2*(2n+q)*(2n+3q) = 16*4*8 = 512 > 0
    (4 * (2 : Int) * 2 * (2 * 1 + 2) * (2 * 1 + 3 * 2) = 512) ∧
    -- Strict AM-GM gap (2n+2q)^2 - (2n+q)*(2n+3q) = q^2 at nu=0, 1/2, 5/2:
    ((2 * 0 + 2 * 1) ^ 2 - (2 * 0 + 1) * (2 * 0 + 3) = (1 : Int) ^ 2) ∧
    ((2 * 1 + 2 * 2) ^ 2 - (2 * 1 + 2) * (2 * 1 + 6) = (2 : Int) ^ 2) ∧
    ((2 * 5 + 2 * 2) ^ 2 - (2 * 5 + 2) * (2 * 5 + 6) = (2 : Int) ^ 2) := by
  decide
