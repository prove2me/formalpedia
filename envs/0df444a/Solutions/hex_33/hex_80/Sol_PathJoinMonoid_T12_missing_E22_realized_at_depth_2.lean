-- Prove2me | solution 1 for PathJoinMonoid.T12_missing_E22_realized_at_depth_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:30:43.230064+00:00
-- url     : https://prove2.me/submissions/d79c0ae3-5fb0-4ffc-b91b-5ffb16413101

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    mul ⟨0, 0, 1, 0⟩ ⟨0, -1, 0, 0⟩ = ⟨0, 0, 0, -1⟩ ∧
    mul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  constructor <;> decide
