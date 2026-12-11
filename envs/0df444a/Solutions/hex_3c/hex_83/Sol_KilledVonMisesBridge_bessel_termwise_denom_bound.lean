-- Prove2me | solution 1 for KilledVonMisesBridge.bessel_termwise_denom_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:10:03.482211+00:00
-- url     : https://prove2.me/submissions/23689462-83ff-431f-ace8-2c5ba1b796fd

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (k j : Nat) :
    k + 1 ≤ k + 1 + j := by
  omega
