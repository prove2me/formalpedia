-- Prove2me | solution 1 for SymQStab.Nine.slab04
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:15.404805+00:00
-- url     : https://prove2.me/submissions/ee4e19be-8847-4f64-a547-87a37f38e63b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_84.hex_04.Thm_SymQStab_Nine_slab04SmallW1
import Theorems.hex_a2.hex_fe.Thm_SymQStab_Nine_slab04LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (93 / 200) (99 / 200) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab04SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab04LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
