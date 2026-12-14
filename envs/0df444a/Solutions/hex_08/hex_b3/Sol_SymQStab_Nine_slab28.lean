-- Prove2me | solution 1 for SymQStab.Nine.slab28
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:49.991233+00:00
-- url     : https://prove2.me/submissions/d3e72322-1eef-4bbb-9629-8a1ea47ad2b6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_24.hex_c4.Thm_SymQStab_Nine_slab28SmallW1
import Theorems.hex_e8.hex_16.Thm_SymQStab_Nine_slab28LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (71 / 100) (723 / 1000) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab28SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab28LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
