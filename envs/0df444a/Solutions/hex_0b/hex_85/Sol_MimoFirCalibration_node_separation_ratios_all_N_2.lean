-- Prove2me | solution 2 for MimoFirCalibration.node_separation_ratios_all_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:00:52.882327+00:00
-- url     : https://prove2.me/submissions/7e5e1e1f-405b-447e-9d2b-72991fcf7272

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (N : Nat) (hN : 7 ≤ N) :
    let S := (N + 5) / 3
    4 ≤ S ∧ 7 * S ≤ 4 * N ∧ 5 * S ≤ 4 * (2 * S - 3) := by
  omega
