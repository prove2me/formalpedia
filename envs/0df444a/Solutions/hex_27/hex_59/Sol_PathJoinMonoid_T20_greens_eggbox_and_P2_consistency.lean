-- Prove2me | solution 1 for PathJoinMonoid.T20_greens_eggbox_and_P2_consistency
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:31:29.12069+00:00
-- url     : https://prove2.me/submissions/4ea9cc7f-d7b1-48e6-a66a-dd21e75d2280

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open PathJoinMonoid

theorem solution :
    (M13.filter (fun x => intEq (det x) 1)).length = 4 ∧
    (M13.filter (fun x => intEq (det x) 0 && !(x == ⟨0, 0, 0, 0⟩))).length = 8 ∧
    psi ⟨-1, 0, 0, 1⟩ = ⟨-1, 0, 0, -1⟩ ∧
    M13.contains (psi ⟨-1, 0, 0, 1⟩) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
