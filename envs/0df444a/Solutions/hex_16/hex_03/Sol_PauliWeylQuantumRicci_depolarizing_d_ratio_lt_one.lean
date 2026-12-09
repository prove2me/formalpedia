-- Prove2me | solution 1 for PauliWeylQuantumRicci.depolarizing_d_ratio_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:13:00.303767+00:00
-- url     : https://prove2.me/submissions/7a5861ef-e4d0-46cd-9abc-2a3b4b5d3279

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (d : Nat) (hd : d ≥ 2) :
    d + 3 < 2 * (d + 1) := by
  omega
