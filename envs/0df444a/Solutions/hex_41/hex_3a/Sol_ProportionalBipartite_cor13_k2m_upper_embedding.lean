-- Prove2me | solution 1 for ProportionalBipartite.cor13_k2m_upper_embedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:47:22.055122+00:00
-- url     : https://prove2.me/submissions/3b0ffd5a-a3f9-47ea-8da9-af83dcbf0c7a

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (m : Nat) (hm : 2 ≤ m) :
    3 ≤ 2 + m / 2 ∧ m ≤ 2 * (2 + m / 2) - 3 := by omega
