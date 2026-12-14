-- Prove2me | solution 1 for SymQStab.Nine.slab07
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:11:18.648364+00:00
-- url     : https://prove2.me/submissions/bac477b2-7453-4a2a-ad7f-e9dadcdc073a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_f3.hex_d0.Thm_SymQStab_Nine_slab07SmallW1
import Theorems.hex_10.hex_32.Thm_SymQStab_Nine_slab07LargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 MonotoneSlabStrict)

theorem solution :
    MonotoneSlabStrict (53 / 100) (271 / 500) := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.slab07SmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.slab07LargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
