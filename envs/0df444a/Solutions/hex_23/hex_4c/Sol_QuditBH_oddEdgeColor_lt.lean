-- Prove2me | solution 1 for QuditBH.oddEdgeColor_lt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:15.612013+00:00
-- url     : https://prove2.me/submissions/df38cb72-ddf2-4c76-85d4-a6832d0a1769

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (K u v : Nat) (hK : 0 < K) : oddEdgeColor K u v < K := by
  unfold oddEdgeColor
  exact Nat.mod_lt _ hK
