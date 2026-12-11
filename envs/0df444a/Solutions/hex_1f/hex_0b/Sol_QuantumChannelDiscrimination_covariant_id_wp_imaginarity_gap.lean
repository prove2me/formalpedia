-- Prove2me | solution 1 for QuantumChannelDiscrimination.covariant_id_wp_imaginarity_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:07:58.536931+00:00
-- url     : https://prove2.me/submissions/51503a5e-475b-49b0-b71d-ae1be853c0a4

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Int) (hd : 2 ≤ d) :
    2 * d - 2 * (d - 1) = 2 ∧ 0 < d + 1 := by
  omega
