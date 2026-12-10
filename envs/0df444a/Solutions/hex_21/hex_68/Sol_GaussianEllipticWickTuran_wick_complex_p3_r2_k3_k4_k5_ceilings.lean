-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_complex_p3_r2_k3_k4_k5_ceilings
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:03:59.629246+00:00
-- url     : https://prove2.me/submissions/621f33f4-53a3-405b-82a4-1b3b7b191a3e

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    -- Condition: beta * (8848/10000) > k/20 + (19/20)*(1 - beta)
    -- <-> beta * (8848 + 9500) > 500 * k + 9500 <-> beta * 18348 > 500 * k + 9500 (for beta = B/10000)
    -- <-> B * 18348 > (500 * k + 9500) * 10000
    (500 * 3 + 9500 : Int) * 10000 < 5996 * 18348 ∧
    (500 * 4 + 9500 : Int) * 10000 < 6268 * 18348 ∧
    (500 * 5 + 9500 : Int) * 10000 < 6541 * 18348 ∧
    5996 * 5 < 3 * 10000 ∧
    6268 * 25 < 16 * 10000 ∧
    6541 * 3 < 2 * 10000 := by decide
