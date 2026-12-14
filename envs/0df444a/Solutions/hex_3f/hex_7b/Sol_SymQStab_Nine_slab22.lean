-- Prove2me | solution 1 for SymQStab.Nine.slab22
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:35.186708+00:00
-- url     : https://prove2.me/submissions/abd44486-cf95-449e-8ce9-3522893d2a96
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_a0.hex_51.Thm_SymQStab_Nine_slab22SmallW1
import Theorems.hex_7d.hex_8f.Thm_SymQStab_Nine_slab22LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (653 / 1000) (661 / 1000) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab22SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab22LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
