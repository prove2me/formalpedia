-- Prove2me | solution 1 for SymQStab.Nine.slab34
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T13:15:46.840925+00:00
-- url     : https://prove2.me/submissions/dfdb4e22-747a-4bd4-a4cc-dec70c1fe5fb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_0a.hex_65.Thm_SymQStab_Nine_slab34SmallW1
import Theorems.hex_be.hex_59.Thm_SymQStab_Nine_slab34LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (41 / 50) (17 / 20) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab34SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab34LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
