-- Prove2me | solution 1 for SymQStab.Nine.slab14
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:24.941211+00:00
-- url     : https://prove2.me/submissions/cf4a1f53-9bdf-4ddf-b1da-47aa3dd0b055
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_b7.hex_37.Thm_SymQStab_Nine_slab14SmallW1
import Theorems.hex_06.hex_1a.Thm_SymQStab_Nine_slab14LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (147 / 250) (149 / 250) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab14SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab14LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
