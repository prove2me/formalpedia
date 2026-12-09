-- Prove2me | solution 2 for ProportionalBipartite.cor13_m_4r_plus_2_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:49:02.453407+00:00
-- url     : https://prove2.me/submissions/48186a45-e14a-44a6-84d7-d13ece63e229

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (r : Nat) (hr : 1 ≤ r) :
    let P : PinchParams := ⟨0, 0, r, hr⟩
    P.a = 2 ∧ P.b = 4 * r + 2 ∧ P.k + 1 = 2 + (4 * r + 2) / 2 := by
  dsimp only
  unfold PinchParams.a PinchParams.b PinchParams.k PinchParams.pow2
  dsimp only
  have hp : (2 : Nat) ^ (0 + 1) = 2 := rfl
  rw [hp]
  exact ⟨by omega, by omega, by omega⟩
