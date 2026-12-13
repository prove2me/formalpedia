-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_exact_plan_transition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:35:12.855224+00:00
-- url     : https://prove2.me/submissions/5601c9d4-8e6e-4d68-b8a9-8d3a6698fe62

import Definitions.hex_c9.hex_b2.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryExactPlanTransition
import Theorems.hex_58.hex_d1.Thm_DynApproxIdx_Main_native_good_global_dictionary_plan_transition
import Theorems.hex_91.hex_65.Thm_DynApproxIdx_Main_native_good_global_dictionary_edit_transition
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryExactPlanTransition NativeGoodGlobalDictionaryPlanTransition
open NativeGoodGlobalDictionaryImage NativeGoodGlobalDictionaryEditTransition
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativePatchWindowCommit NativePatchWindowLoad
open NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission
open FixedScaleController SignatureProvenance SignatureArena RangeTree.RAM

theorem solution : NativeGoodGlobalDictionaryExactPlanTransition.Spec := by
  intro bits σ p next wo wn root so sn L' L'' u v ids text lower upper left right hImage hTable
    hRoot hEmitted hPublished hNextDictionary hNextVocabulary hspells hleft hright
  rcases hTable with ⟨hPlaced, hModel, hFloor⟩
  have hGlobal := native_good_global_dictionary_plan_transition σ p next wo wn root so sn L' L'' u v
    ids text lower upper left right hImage ⟨hPlaced, hModel, hFloor⟩ hRoot hEmitted hPublished
    hNextDictionary hNextVocabulary hspells hleft hright
  rcases hGlobal with ⟨hHolds, hNextModel, hNextSpells, hNextLeft, hNextRight⟩
  rcases hImage with ⟨hTop, hCursor, _, _, _, _, _⟩
  let registered := (SignatureArena.observe u).put 50 p.root
  have hFrames : NativeSignatureReachabilityTransport.Frames
      (SignatureArena.observe u).mem registered.mem
      (SignatureProvenance.optional (SignatureArena.observe u) (header + 9) p.dictionary) := by
    intro i hi k hk
    have hFloorI := hFloor i hi
    have hne : i + k ≠ 50 := by omega
    simp [registered, NatState.put, Function.update_of_ne hne]
  have hRootReg : registered.mem 50 = (SignatureArena.observe u).mem (header + 9) := by
    simp [registered, NatState.put, hRoot]
  have hOptionalEq := (native_transport_signature_reachable_records.2.2
    p.radix (RangeTree.RAM.cap σ) p.current.top p.radix p.current.top
    (header + 9) 50 (SignatureArena.observe u) registered p.dictionary
    hPlaced le_rfl le_rfl hRootReg hFrames).2
  have hFloorReg : ∀ i ∈ SignatureProvenance.optional registered 50 p.dictionary, 160 ≤ i := by
    intro i hi
    have hiHeader : i ∈ SignatureProvenance.optional (SignatureArena.observe u)
        (header + 9) p.dictionary := by
      rw [← hOptionalEq]
      exact hi
    exact hFloor i hiHeader
  have hEdit := native_good_global_dictionary_edit_transition σ p wo wn root so sn L' L'' u v
    hTop hRoot hFloorReg hEmitted hPublished
  rcases hEdit with ⟨_, hModel', hPlaced', hFloor'⟩
  have hPlacedNext : optionPlaced p.radix (RangeTree.RAM.cap σ) (p.current.top + wo + wn)
      (SignatureArena.observe v) (header + 9) next.dictionary := by
    rw [hNextDictionary]
    simpa [NativeExecuteEditLayer.Plan.relay, NativeExecuteEditLayer.Plan.middleTable,
      NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window,
      NativeEmitParentPatch.edges] using hPlaced'
  have hModelFinal : models next.dictionary next.vocabulary := by
    rw [hNextDictionary, hNextVocabulary]
    simpa [NativeExecuteEditLayer.Plan.relay, NativeExecuteEditLayer.Plan.middleTable,
      NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window,
      NativeEmitParentPatch.edges] using hModel'
  have hFloorNext : ∀ i ∈ SignatureProvenance.optional (SignatureArena.observe v)
      (header + 9) next.dictionary, 160 ≤ i := by
    rw [hNextDictionary]
    simpa [NativeExecuteEditLayer.Plan.relay, NativeExecuteEditLayer.Plan.middleTable,
      NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window,
      NativeEmitParentPatch.edges] using hFloor'
  exact ⟨hHolds, hPlacedNext, hModelFinal, hFloorNext, hNextSpells, hNextLeft, hNextRight⟩
