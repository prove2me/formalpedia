-- Prove2me | solution 1 for ProportionalBipartite.cor13_m_4r_plus_2_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:44:16.207315+00:00
-- url     : https://prove2.me/submissions/a84ef591-b0aa-481e-b13b-1dd6ab051d89

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (r : Nat) (hr : 1 ≤ r) :
    let P : PinchParams := ⟨0, 0, r, hr⟩
    P.a = 2 ∧ P.b = 4 * r + 2 ∧ P.k + 1 = 2 + (4 * r + 2) / 2 := by
  intro P
  simp only [P, PinchParams.a, PinchParams.b, PinchParams.k, PinchParams.pow2, Nat.zero_add, Nat.pow_one]
  refine ⟨trivial, ?_, ?_⟩ <;> omega
