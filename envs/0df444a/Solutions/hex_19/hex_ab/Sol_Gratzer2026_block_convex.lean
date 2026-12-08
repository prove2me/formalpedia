-- Prove2me | solution 1 for Gratzer2026.block_convex
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:05.503019+00:00
-- url     : https://prove2.me/submissions/22a82694-6e15-428b-b758-b09286280d0d

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

theorem solution {α : Type*} [Lattice α] (c : LatticeCon α) {a x b : α} (hax : a ≤ x)
    (hxb : x ≤ b) (hab : c.r a b) : c.r a x := by
  have h := c.inf hab (c.refl x)
  rwa [inf_eq_left.2 hax, inf_eq_right.2 hxb] at h


