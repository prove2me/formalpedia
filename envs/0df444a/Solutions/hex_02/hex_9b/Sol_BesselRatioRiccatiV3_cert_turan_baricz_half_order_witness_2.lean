-- Prove2me | solution 2 for BesselRatioRiccatiV3.cert_turan_baricz_half_order_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:33:54.198657+00:00
-- url     : https://prove2.me/submissions/27b781eb-bb75-4864-b4b2-75df8fd23be7

theorem solution :
    -- nu = 1/2: 2*nu + 1 = 2, x = 2, r = 1/2:
    -- r' = 1 - (2/2)*(1/2) - 1/4 = 1/4 > 0;
    -- Turan deficit = 1 - (1/2)*(1/2) - 1/4 = 1/2 = r' + r/x = 1/4 + 1/4 > 1/4!
    let derivNum : Int := 2 * 2 * 2 * 2 - (2 * 1 + 2) * 1 * 1 * 2 - 2 * 2 * 1 * 1 -- 16 - 8 - 4 = 4
    let turanNum : Int := 2 * 2 * 2 * 2 - 2 * 1 * 1 * 1 * 2 - 2 * 2 * 1 * 1       -- 16 - 4 - 4 = 8
    derivNum = 4 ∧ turanNum = 8 ∧ turanNum = derivNum + 2 * 1 * 1 * 2 := by
  decide
