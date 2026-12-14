-- Prove2me | solution 4 for PathJoinMonoid.T20_greens_eggbox_and_P2_consistency
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:19:00.774176+00:00
-- url     : https://prove2.me/submissions/262db5ef-e717-4d40-9c07-bb4115186ad2

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (M13.filter (fun x => intEq (det x) 1)).length = 4 ∧
    (M13.filter (fun x => intEq (det x) 0 && !(x == ⟨0, 0, 0, 0⟩))).length = 8 ∧
    psi ⟨-1, 0, 0, 1⟩ = ⟨-1, 0, 0, -1⟩ ∧
    M13.contains (psi ⟨-1, 0, 0, 1⟩) = true := by
  first | rfl | decide
