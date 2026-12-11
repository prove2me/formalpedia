-- Prove2me | solution 2 for PathJoinMonoid.T12_missing_E22_realized_at_depth_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:31:15.594961+00:00
-- url     : https://prove2.me/submissions/2183ae05-98c4-4ad0-a33b-34237bb96890

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    mul ⟨0, 0, 1, 0⟩ ⟨0, -1, 0, 0⟩ = ⟨0, 0, 0, -1⟩ ∧
    mul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  exact ⟨rfl, rfl⟩
