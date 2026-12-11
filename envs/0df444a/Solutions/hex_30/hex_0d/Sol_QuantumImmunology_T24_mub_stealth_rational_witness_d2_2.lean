-- Prove2me | solution 2 for QuantumImmunology.T24_mub_stealth_rational_witness_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:57:37.212567+00:00
-- url     : https://prove2.me/submissions/114f365b-45db-4b51-ba89-5e2b47b3b09e

theorem solution :
    let alpha2 := (4 : Int)
    let g2 := (3 : Int)
    let d := (2 : Int)
    let p4 := (3 : Int) -- p = 3/4
    -- d*alpha2*p4^2 - 4*d*(alpha2 - g2)*p4 - 16*g2 = 0
    d * alpha2 * (p4 * p4) - 4 * d * (alpha2 - g2) * p4 - 16 * g2 = 0 := by
  decide
