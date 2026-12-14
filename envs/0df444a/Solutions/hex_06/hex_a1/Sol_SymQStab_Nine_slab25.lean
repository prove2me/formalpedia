-- Prove2me | solution 1 for SymQStab.Nine.slab25
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:43.831715+00:00
-- url     : https://prove2.me/submissions/15151e80-e39f-4c90-80d9-831d33b385b9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_b3.hex_4c.Thm_SymQStab_Nine_slab25SmallW1
import Theorems.hex_53.hex_fa.Thm_SymQStab_Nine_slab25LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (169 / 250) (687 / 1000) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab25SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab25LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
