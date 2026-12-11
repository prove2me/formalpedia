-- Prove2me | solution 1 for QuantumChannelDiscrimination.ucd_wh_double_helstrom_boost
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:11:09.938476+00:00
-- url     : https://prove2.me/submissions/df275872-4308-4723-bec6-e48710e2a8ae

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Int) (hd : 2 ≤ d) :
    2 * d - 2 * (d - 1) = 2 ∧ d - (d - 1) = 1 ∧ 0 < d + 1 := by
  omega
