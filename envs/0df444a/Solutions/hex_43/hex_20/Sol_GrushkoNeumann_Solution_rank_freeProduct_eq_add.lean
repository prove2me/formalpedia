-- Prove2me | solution 1 for GrushkoNeumann.Solution.rank_freeProduct_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:38:20.105042+00:00
-- url     : https://prove2.me/submissions/d17a5c98-52e7-4985-bb6f-1314e4144701

import Definitions.hex_81.hex_0b.Def_GrushkoNeumann
import Definitions.hex_1f.hex_e2.Def_GrushkoNeumann_Solution
import Theorems.hex_fc.hex_5a.Thm_GrushkoNeumann_rank_freeProduct_eq_add
import Theorems.hex_8c.hex_45.Thm_MarshallHall_rank_freeProduct_eq_add


set_option autoImplicit true
open Monoid.Coprod
universe u
theorem _root_.solution {G H : Type u} [Group G] [Group H]
    [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H := by
  exact GrushkoNeumann.rank_freeProduct_eq_add
