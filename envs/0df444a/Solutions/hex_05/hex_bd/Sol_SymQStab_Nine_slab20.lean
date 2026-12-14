-- Prove2me | solution 1 for SymQStab.Nine.slab20
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:30.540234+00:00
-- url     : https://prove2.me/submissions/53aeb4dc-07e0-494b-a559-8105c9a2a5ab
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_9b.hex_dc.Thm_SymQStab_Nine_slab20SmallW1
import Theorems.hex_da.hex_73.Thm_SymQStab_Nine_slab20LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (637 / 1000) (129 / 200) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab20SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab20LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
