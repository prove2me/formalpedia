-- Prove2me | solution 1 for SymQStab.Nine.slab15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:25.869557+00:00
-- url     : https://prove2.me/submissions/422cfba5-3039-4ec6-bf46-5cf014f4e090
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_cd.hex_6c.Thm_SymQStab_Nine_slab15SmallW1
import Theorems.hex_e5.hex_3c.Thm_SymQStab_Nine_slab15LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (149 / 250) (151 / 250) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab15SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab15LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
