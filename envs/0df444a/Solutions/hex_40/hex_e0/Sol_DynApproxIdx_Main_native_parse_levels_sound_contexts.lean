-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_sound_contexts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:55:23.17637+00:00
-- url     : https://prove2.me/submissions/20ca037b-77f5-42f0-b4a0-cef1a14133e4

import Definitions.hex_e0.hex_4e.Def_DynApproxIdx_Main_NativeParseLevelsSoundContexts
import Theorems.hex_c9.hex_2e.Thm_DynApproxIdx_Main_native_parse_levels_layer_contexts

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsSoundContexts
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeParseLevels (Image)
open DynApproxIdx.Main.NativeParseLevelsSound (Family)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeFaithfulLayerUpdateContextsExtended
open DynApproxIdx.Main.NativePatchEmission (op)
open DynApproxIdx.Main.MeasuredSequence (Sound splice)
open DynApproxIdx.Main.OrderedNameTable (orderOps)

theorem solution : NativeParseLevelsSoundContexts.Spec := by
  intro ops arenas D H top U rows xs dones decs names state j L bits p b wo wn root so sn L0 L1 s d
    hImage hj hModel hDec hName hOriginal hDecode hNamePlan hVocab hOpImage hOpPlan hB hEmitted
    hSpell hLeft hRight hSide hTarget hWidth hFlag hRows hMode t ht
  rcases hImage with ⟨hParse, hFamily⟩
  have hSound : Sound orderOps p.current.original := by
    rw [hOriginal]
    exact hFamily j hj
  exact native_parse_levels_layer_contexts ops arenas D H top U rows xs dones decs names state
    j L p b wo wn root so sn L0 L1 s d hParse hj hModel hDec hName hOriginal hDecode hNamePlan
    hVocab hOpImage hOpPlan hB hEmitted hSpell hLeft hRight hSide hTarget hWidth hFlag hRows hMode
    hSound t ht
