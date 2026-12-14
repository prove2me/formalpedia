-- Prove2me | solution 1 for SymQStab.Nine.slab21
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:31.962657+00:00
-- url     : https://prove2.me/submissions/8c37ae84-98c1-472c-80ff-01a3495f28dc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_a5.hex_1f.Thm_SymQStab_Nine_slab21SmallW1
import Theorems.hex_d4.hex_39.Thm_SymQStab_Nine_slab21LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (129 / 200) (653 / 1000) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab21SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab21LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
