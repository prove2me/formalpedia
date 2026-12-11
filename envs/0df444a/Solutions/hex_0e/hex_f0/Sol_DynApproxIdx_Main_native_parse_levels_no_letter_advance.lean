-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_no_letter_advance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T21:49:47.328043+00:00
-- url     : https://prove2.me/submissions/b6fcc1b1-dc8d-4bb9-909e-458e7416ba16

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Theorems.hex_ee.hex_ec.Thm_DynApproxIdx_Main_native_parse_levels_sound_advance
import Theorems.hex_f6.hex_8f.Thm_DynApproxIdx_Main_native_edit_layer_no_letter

open DynApproxIdx.Main
open NativeParseLevels NativeParseLevelsAdvance NativeParseLevelsSoundAdvance NativeParseLevelsNoLetter
open NativeParseLevelsSound NativeEditLayerNoLetter
open MeasuredSequence

theorem solution : NativeParseLevelsNoLetter.Spec := by
  intro ops arenas D H top U rows xs dones decs names s d j words p done dec name himage hj hsep hhigh hspace hsource houtput hfaithful
  have himageSound := himage.1
  have hadvance := native_parse_levels_sound_advance ops arenas D H top U rows xs dones decs names s d
    j words p done dec name himageSound hj hsep hhigh hspace hsource houtput hfaithful
  refine ⟨⟨hadvance.1, ?_⟩, hadvance.2⟩
  intro l hl
  by_cases hEq : l = j
  · subst l
    have hNoOld : NativeEditLayerNoLetter.NoLetter p.current.original := by
      rw [hsource]
      exact himage.2 j hj
    have hOldSound : Sound OrderedNameTable.orderOps p.current.original := by
      rw [hsource]
      exact himageSound.2 j hj
    have hNoResult := native_edit_layer_no_letter p hOldSound hNoOld
    simpa [Function.update] using hNoResult
  · simpa [Function.update, hEq] using himage.2 l hl
