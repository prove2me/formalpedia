-- Prove2me | solution 1 for SymQStab.Nine.slab02
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T13:15:44.657823+00:00
-- url     : https://prove2.me/submissions/74c1a4aa-efcf-4f55-b63c-b75496727b02
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_5c.hex_6a.Thm_SymQStab_Nine_slab02SmallW1
import Theorems.hex_47.hex_8e.Thm_SymQStab_Nine_slab02LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (17 / 50) (2 / 5) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab02SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab02LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
