-- Prove2me | solution 2 for ProportionalBipartite.cor13_k2m_upper_embedding
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:48:45.635111+00:00
-- url     : https://prove2.me/submissions/cea0b323-9179-417b-9bf8-a73961615f72

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (m : Nat) (hm : 2 ≤ m) :
    3 ≤ 2 + m / 2 ∧ m ≤ 2 * (2 + m / 2) - 3 :=
  ⟨by omega, by omega⟩
