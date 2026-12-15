-- Prove2me | solution 1 for LangtonsAnt.moveCell_par
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:33.883531+00:00
-- url     : https://prove2.me/submissions/11f7c9ea-6a9b-40a1-92e8-3648ff291334

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

open LangtonsAnt in
theorem solution {L : Leveling} {a b : Int} (hab : a ≤ b) (n₁ n₂ : Nat) (z : Cell) :
    moveCell L a n₁ (moveCell L b n₂ z) =
      if L.lev z < a then z
      else if L.lev z < b then z + Cell.nsmul n₁ L.u
      else z + Cell.nsmul n₂ L.u + Cell.nsmul n₁ L.u := by
  by_cases h1 : L.lev z < a
  · have h2 : L.lev z < b := by omega
    simp [moveCell, h1, h2]
  · by_cases h2 : L.lev z < b
    · simp [moveCell, h1, h2]
    · have h3 : ¬ L.lev (z + Cell.nsmul n₂ L.u) < a := by rw [L.lev_add_nsmul]; omega
      simp [moveCell, h1, h2, h3]
