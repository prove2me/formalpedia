-- Prove2me | solution 1 for LangtonsAnt.Side.opp
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:37.621908+00:00
-- url     : https://prove2.me/submissions/a8f4a395-525c-43ac-8249-00836e03e206

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany

open LangtonsAnt in
theorem solution {LB L : Leveling} (h : Opp LB L) {b : Int} {P : Nat} {τ : State}
    (hc : ∀ i, i ≤ P → LB.lev (run i τ).pos < b - 4) : Side LB b L.u P τ :=
  Or.inl ⟨hc, fun p hp => by
    have e1 := h.lev (p + L.u)
    have e2 := h.lev p
    have e3 := L.lev_add p
    omega⟩
