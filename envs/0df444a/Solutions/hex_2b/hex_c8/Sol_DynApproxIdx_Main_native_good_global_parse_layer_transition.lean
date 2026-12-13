-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_parse_layer_transition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:43:43.198831+00:00
-- url     : https://prove2.me/submissions/7a23403f-7083-4e5a-9871-e94ed84c8fa3

import Definitions.hex_eb.hex_0e.Def_DynApproxIdx_Main_NativeGoodGlobalParseLayerTransition
import Theorems.hex_ac.hex_23.Thm_DynApproxIdx_Main_native_good_global_dictionary_image
import Theorems.hex_0e.hex_f0.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_advance

open DynApproxIdx.Main
open NativeGoodGlobalParseLayerTransition NativeGoodGlobalDictionaryImage NativeParseLevelsNoLetter
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeParseLevelsKeep NativeParseLevelsSoundAdvance
open NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission
open FixedScaleController DirectoryParseRepair SignatureProvenance SignatureArena RangeTree.RAM

theorem solution : NativeGoodGlobalParseLayerTransition.Spec := by
  intro bits σ D H top U ops arenas rows xs dones decs names s d j words p done dec name
    wo wn root so sn L' L'' u v hParse hGlobal hu hv hj hsep hhigh hspace htop hsource
    houtput hfaithful hTable hRoot hEmitted hPublished hwords
  rcases hTable with ⟨hPlaced, hModel, hFloor⟩
  have hGlobalU : Holds σ p.radix p.current.top (SignatureArena.observe u) := by
    simpa [← htop, hu] using hGlobal
  have hRootU : p.root = (SignatureArena.observe u).mem (header + 9) := by
    simpa [hu] using hRoot
  have hParse' := native_parse_levels_no_letter_advance ops arenas D H top U rows xs dones decs names
    s d j words p done dec name hParse hj hsep hhigh hspace hsource houtput hfaithful
  have hGlobal' := native_good_global_dictionary_image.2 σ p wo wn root so sn L' L'' u v
    hGlobalU ⟨p.vocabulary, by simpa [← htop, hu] using hPlaced,
      by simpa [hu] using hModel, by simpa [hu] using hFloor⟩ hRootU hEmitted hPublished
  have hGlobalResult : Holds σ p.radix (top + words) (SignatureArena.observe v) := by
    simpa [htop, hwords, Nat.add_assoc] using hGlobal'
  exact ⟨hParse'.1, hGlobalResult⟩
