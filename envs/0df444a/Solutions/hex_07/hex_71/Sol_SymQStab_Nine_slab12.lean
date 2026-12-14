-- Prove2me | solution 1 for SymQStab.Nine.slab12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:23.140848+00:00
-- url     : https://prove2.me/submissions/a0cf0334-15fc-4879-a3e8-07c115e4102b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_7f.hex_7c.Thm_SymQStab_Nine_slab12SmallW1
import Theorems.hex_45.hex_51.Thm_SymQStab_Nine_slab12LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (143 / 250) (29 / 50) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab12SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab12LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
