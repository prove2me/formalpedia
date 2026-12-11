-- Prove2me | solution 2 for PathJoinMonoid.T20_greens_eggbox_and_P2_consistency
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:33:13.623432+00:00
-- url     : https://prove2.me/submissions/9228d20f-cf23-42df-9f68-19950e900eb1

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    (M13.filter (fun x => intEq (det x) 1)).length = 4 ∧
    (M13.filter (fun x => intEq (det x) 0 && !(x == ⟨0, 0, 0, 0⟩))).length = 8 ∧
    psi ⟨-1, 0, 0, 1⟩ = ⟨-1, 0, 0, -1⟩ ∧
    M13.contains (psi ⟨-1, 0, 0, 1⟩) = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩
