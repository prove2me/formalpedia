-- Prove2me | solution 1 for MimoFirCalibration.node_separation_ratios_all_N
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:58:27.292342+00:00
-- url     : https://prove2.me/submissions/804db97f-392a-4844-a58e-86c498bab50d

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (N : Nat) (hN : 7 ≤ N) :
    let S := (N + 5) / 3
    4 ≤ S ∧ 7 * S ≤ 4 * N ∧ 5 * S ≤ 4 * (2 * S - 3) := by
  intro S
  omega
