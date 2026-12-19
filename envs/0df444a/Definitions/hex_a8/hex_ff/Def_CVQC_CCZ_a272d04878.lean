-- Prove2me | Definitions.hex_a8.hex_ff.Def_CVQC_CCZ_a272d04878
-- name    : CVQC_CCZ_a272d04878
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:09:06.134226+00:00
-- url     : https://prove2.me/theorems/a8ff9f58-48ac-5a01-bf97-5021002855d3
-- title:
--   Typed key states and use-step updates for native CCZ distillation
-- statement:
--   - **CCZ Use State Patch.** Read both the measured keys and the current recipient keys. The controlled CNOT uses the latter when it installs Bell frames and the Pauli correction on the separate third live packet.
--   - **CCZ Typed Key State.** The typed replay tracks the actual Pauli pads, while the verifier implementation stores their packed physical bit strings.
--   - **CCZ Typed Use Steps.** Physical read and write placements together with the original keys of those same selected packet rows.
--   - **CCZ Typed Static Steps.** The outer encoder and decoder transport the actual physical packet keys. Their gate-only command returns no bits used by the verifier.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZUseStatePatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZUseStatePatch.lean), [Lem_QSampVerif_ProtocolCCZTypedKeyState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZTypedKeyState.lean), [Lem_QSampVerif_ProtocolCCZTypedUseSteps](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZTypedUseSteps.lean), [Lem_QSampVerif_ProtocolCCZTypedStaticSteps](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZTypedStaticSteps.lean), [Lem_QSampVerif_CCZNativeHonestStatic](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestStatic.lean), [Lem_QSampVerif_CCZNativeParallelUseInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeParallelUseInput.lean), [Lem_QSampVerif_CCZNativeUseBankSeparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseBankSeparation.lean), [Lem_QSampVerif_CCZNativeUseBankSemantics](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseBankSemantics.lean), [Lem_QSampVerif_CCZNativePlacedUseLayer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedUseLayer.lean), [Lem_QSampVerif_CCZNativeUseWorking](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseWorking.lean), [Lem_QSampVerif_CCZNativeHonestControlledUse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestControlledUse.lean), [Lem_QSampVerif_CCZNativeHonestFirstUse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestFirstUse.lean), [Lem_QSampVerif_CCZNativePlacedUseRawRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedUseRawRecord.lean), [Lem_QSampVerif_ProtocolCCZPreludeState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZPreludeState.lean), [Lem_QSampVerif_ProtocolCCZOriginalControlQuotient](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalControlQuotient.lean), [Lem_QSampVerif_ProtocolCCZUseRoundPayload](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZUseRoundPayload.lean), [Lem_QSampVerif_CCZNativeHonestDirectZ](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestDirectZ.lean), [Lem_QSampVerif_CCZNativeHonestLaterH](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestLaterH.lean), [Lem_QSampVerif_ProtocolCCZOriginalPacketKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalPacketKeys.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZUseStatePatch.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_6c.hex_f3.Def_CVQC_Protocol_d5478aff05
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_b3.hex_42.Def_CVQC_CCZ_c17d5a9439
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_4d.hex_9c.Def_CVQC_QuantumCircuits_5d1316e4bb
import Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc
import Definitions.hex_de.hex_a7.Def_CVQC_QuantumCircuits_13665c1257
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZUseStatePatch


set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def cczPlacedKeyContext {v reads writes ambient : ℕ} {roster : List Str}
    (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
    (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster) : Str :=
  tup [packetRows read,tup (List.ofFn fun r => (readOrigin r).code),
    packetRows write,tup (List.ofFn fun r => (writeOrigin r).code)]

noncomputable def cczLiveKeys {v roles ambient : ℕ} {roster : List Str}
    (state : NativeCCZVerifierState) (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (origin : Fin roles → NativeRosterKeyOrigin v roster) (r : Fin roles) : Str :=
  let old := (state.pads[packetKeyAddress place (by positivity) r]?.getD [])
  if old.isEmpty then (origin r).initial else old

/-- Read both the measured keys and the current recipient keys. The
controlled CNOT uses the latter when it installs Bell frames and the
Pauli correction on the separate third live packet. -/
theorem nativeCCZReadKeyGroups_polytime (reads writes : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster)
      (state : NativeCCZVerifierState) (context : Str), state.pads.length = ambient →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin write writeOrigin,context,state.code]) =
        tup [context,tup (List.ofFn (cczLiveKeys state read readOrigin)),
          tup (List.ofFn (cczLiveKeys state write writeOrigin))] := by
  obtain ⟨loadRead,hLoadRead,hr⟩ := nativePlacedCurrentKeys_polytime reads
  obtain ⟨loadWrite,hLoadWrite,hw⟩ := nativePlacedCurrentKeys_polytime writes
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose row hRow hR using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨pads,hPads,hp⟩ := tupField_polytime (0 : Fin 2)
  let group (j : Fin 4) := row j ∘ field 2
  have hGroup (j : Fin 4) : PolyTimeComputable (group j) := (hRow j).comp (hField 2)
  let store := pads ∘ field 4
  have hStore : PolyTimeComputable store := hPads.comp (hField 4)
  let input (rows ids : Fin 4) (w : Str) := tup [field 0 w,field 1 w,group ids w,group rows w,store w]
  have hInput (rows ids : Fin 4) : PolyTimeComputable (input rows ids) := by
    apply tuple_polytime [field 0,field 1,group ids,group rows,store]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hGroup ids
    · exact hGroup rows
    · exact hStore
  let measured := loadRead ∘ input 0 1
  let targets := loadWrite ∘ input 2 3
  have hMeasured : PolyTimeComputable measured := hLoadRead.comp (hInput 0 1)
  have hTargets : PolyTimeComputable targets := hLoadWrite.comp (hInput 2 3)
  refine ⟨fun w => tup [field 3 w,measured w,targets w],tuple_polytime [field 3,measured,targets] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact hMeasured
    · exact hTargets
  intro v ambient roster read readOrigin write writeOrigin state context hLen
  let placed := cczPlacedKeyContext read readOrigin write writeOrigin
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,placed,context,state.code]
  let w := tup (List.ofFn a)
  let b : Fin 4 → Str := ![packetRows read,tup (List.ofFn fun r => (readOrigin r).code),
    packetRows write,tup (List.ofFn fun r => (writeOrigin r).code)]
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hB (j : Fin 4) : group j w = b j := (congrArg (row j) (hA 2)).trans (hR j b)
  have hStore' : store w = tup state.pads := (congrArg pads (hA 4)).trans (hp ![tup state.pads,tup state.controls])
  have hIn (rows ids : Fin 4) : input rows ids w = tup [unary (3*7^v),tup roster,b ids,b rows,tup state.pads] := by
    change tup [field 0 w,field 1 w,group ids w,group rows w,store w] = _
    rw [hA,hA,hB,hB,hStore']
    rfl
  have hMeasured' : measured w = tup (List.ofFn (cczLiveKeys state read readOrigin)) :=
    (congrArg loadRead (hIn 0 1)).trans (hr readOrigin read state.pads hLen)
  have hTargets' : targets w = tup (List.ofFn (cczLiveKeys state write writeOrigin)) :=
    (congrArg loadWrite (hIn 2 3)).trans (hw writeOrigin write state.pads hLen)
  change tup [field 3 w,measured w,targets w] = _
  rw [show field 3 w = context from hA 3,hMeasured',hTargets']

/-- An authenticated use reply is committed at the same actual physical
recipients whose keys were used to compute the proposed update. -/
theorem nativeCCZApplyUsePatch_polytime {reads writes : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster)
      (state : NativeCCZVerifierState) (context : Str) (patch : Option (Fin writes → Str)), state.pads.length = ambient →
      check (tup [context,tup (List.ofFn (cczLiveKeys state read readOrigin)),
          tup (List.ofFn (cczLiveKeys state write writeOrigin))]) = encOpt (patch.map (tup ∘ List.ofFn)) →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin write writeOrigin,context,state.code]) =
        encOpt (patch.map fun keys => ({state with
          pads := nativePadStoreWrite (packetKeyAddress write (by positivity)) keys state.pads}).code) := by
  obtain ⟨load,hLoad,hLoadAt⟩ := nativeCCZReadKeyGroups_polytime reads writes
  obtain ⟨update,hUpdate,hUpdateAt⟩ := nativeCCZCommitPads_polytime writes
  obtain ⟨indices,hIndices,hi⟩ := packetKeyAddresses_polytime writes
  obtain ⟨placed,hPlaced,hp⟩ := tupField_polytime (2 : Fin 5)
  obtain ⟨rows,hRows,hr⟩ := tupField_polytime (2 : Fin 4)
  obtain ⟨state,hState,hs⟩ := tupField_polytime (4 : Fin 5)
  let addr := indices ∘ rows ∘ placed
  have hAddr : PolyTimeComputable addr := hIndices.comp (hRows.comp hPlaced)
  let result := check ∘ load
  have hResult : PolyTimeComputable result := hCheck.comp hLoad
  refine ⟨fun w => update (tup [addr w,result w,state w]),hUpdate.comp (tuple_polytime [addr,result,state] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hAddr
    · exact hResult
    · exact hState
  intro v ambient roster read readOrigin write writeOrigin s context patch hLen hAt
  let con := cczPlacedKeyContext read readOrigin write writeOrigin
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,con,context,s.code]
  let w := tup (List.ofFn a)
  let first := packetKeyAddress write (by positivity)
  have hState' : state w = s.code := hs a
  have hPlaced' : placed w = con := hp a
  have hRows' : rows (placed w) = packetRows write := (congrArg rows hPlaced').trans
    (hr ![packetRows read,tup (List.ofFn fun r => (readOrigin r).code),packetRows write,tup (List.ofFn fun r => (writeOrigin r).code)])
  have hAddr' : addr w = tup (List.ofFn fun r => unary (first r)) :=
    (congrArg indices hRows').trans (hi write (by positivity))
  have hResult' : result w = encOpt (patch.map (tup ∘ List.ofFn)) :=
    (congrArg check (hLoadAt read readOrigin write writeOrigin s context hLen)).trans hAt
  change update (tup [addr w,result w,state w]) = _
  rw [hAddr',hResult',hState']
  exact hUpdateAt first patch s (by intro r; rw [hLen]; exact (write (r,⟨0,by positivity⟩)).isLt)

/-- An authenticated direct reply records a control without changing the
rest of the private state. A preceding physical CNOT uses its own pad patch. -/
theorem nativeCCZApplyControlPatch_polytime {reads : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (retired : Fin 0 × Fin (3*7^v) ↪ Fin ambient) (noWrites : Fin 0 → NativeRosterKeyOrigin v roster)
      (s : NativeCCZVerifierState) (context : Str) (cell : ℕ) (control : Option Str), s.pads.length = ambient →
      cell < s.controls.length →
      check (tup [context,tup (List.ofFn (cczLiveKeys s read readOrigin))]) = encOpt control →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin retired noWrites,context,s.code,unary cell]) =
        encOpt (control.map fun bits => ({s with controls := s.controls.set cell bits}).code) := by
  obtain ⟨load,hLoad,hLoadAt⟩ := nativeCCZReadKeyGroups_polytime reads 0
  obtain ⟨commit,hCommit,hc⟩ := nativeCCZCommitControl_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose part hPart hp using (fun j : Fin 3 => tupField_polytime j)
  let cells (w : Str) := load (tup [field 0 w,field 1 w,field 2 w,field 3 w,field 4 w])
  have hCells : PolyTimeComputable cells := by
    apply hLoad.comp
    apply tuple_polytime [field 0,field 1,field 2,field 3,field 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hField _
  let result (w : Str) := check (tup [part 0 (cells w),part 1 (cells w)])
  have hResult : PolyTimeComputable result := hCheck.comp (((hPart 0).comp hCells).tup2 ((hPart 1).comp hCells))
  refine ⟨fun w => commit (tup [field 5 w,result w,field 4 w]),hCommit.comp (tuple_polytime [field 5,result,field 4] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 5
    · exact hResult
    · exact hField 4
  intro v ambient roster read readOrigin retired noWrites s context cell control hLen hCell hAt
  let con := cczPlacedKeyContext read readOrigin retired noWrites
  let a : Fin 6 → Str := ![unary (3*7^v),tup roster,con,context,s.code,unary cell]
  let w := tup (List.ofFn a)
  let keys := tup (List.ofFn (cczLiveKeys s read readOrigin))
  let empty := tup (List.ofFn (cczLiveKeys s retired noWrites))
  have hA (j : Fin 6) : field j w = a j := hF j a
  have hCells' : cells w = tup [context,keys,empty] := by
    change load (tup [field 0 w,field 1 w,field 2 w,field 3 w,field 4 w]) = _
    rw [hA,hA,hA,hA,hA]
    exact hLoadAt read readOrigin retired noWrites s context hLen
  have hResult' : result w = encOpt control := by
    change check (tup [part 0 (cells w),part 1 (cells w)]) = _
    rw [hCells',show part 0 (tup [context,keys,empty]) = context from hp 0 ![context,keys,empty],
      show part 1 (tup [context,keys,empty]) = keys from hp 1 ![context,keys,empty]]
    exact hAt
  change commit (tup [field 5 w,result w,field 4 w]) = _
  rw [show field 5 w = unary cell from hA 5,hResult',show field 4 w = s.code from hA 4]
  exact hc cell control s hCell

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZTypedKeyState


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval

/-- The typed replay tracks the actual Pauli pads, while the verifier
implementation stores their packed physical bit strings. -/
structure NativeCCZKeyState (v : ℕ) where
  pads : List (Option (Pad (Positions v)))
  controls : List Str

namespace NativeCCZKeyState

variable {v : ℕ}

private def cvqcPrivate2_padCode : Option (Pad (Positions v)) → Str
  | none => []
  | some p => nativePacketKey p

def verifierState (s : NativeCCZKeyState v) : NativeCCZVerifierState :=
  ⟨s.pads.map cvqcPrivate2_padCode,s.controls⟩

def initial (wires nodes : ℕ) : NativeCCZKeyState v := ⟨List.replicate wires none,List.replicate (42*nodes) []⟩

theorem initial_verifierState (wires nodes : ℕ) :
    (initial (v := v) wires nodes).verifierState = NativeCCZVerifierState.initial wires nodes := by
  simp [initial,verifierState,NativeCCZVerifierState.initial,cvqcPrivate2_padCode]

noncomputable def live {roles ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (origin : Fin roles → NativeRosterKeyOrigin v roster) (r : Fin roles) :
    Pad (Positions v) :=
  let o := origin r
  (s.pads[packetKeyAddress place (by positivity) r]?.getD none).getD
    (nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row)

theorem live_verifierState {roles ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (origin : Fin roles → NativeRosterKeyOrigin v roster) (r : Fin roles) :
    cczLiveKeys s.verifierState place origin r = nativePacketKey (s.live place origin r) := by
  let atWire := packetKeyAddress place (by positivity) r
  change (if ((s.pads.map cvqcPrivate2_padCode)[atWire]?.getD []).isEmpty then (origin r).initial else (s.pads.map cvqcPrivate2_padCode)[atWire]?.getD []) = _
  rw [List.getElem?_map]
  change (if ((s.pads[atWire]?.map cvqcPrivate2_padCode).getD []).isEmpty then (origin r).initial else (s.pads[atWire]?.map cvqcPrivate2_padCode).getD []) =
    nativePacketKey ((s.pads[atWire]?.getD none).getD (nativePreparedPacketKeys (origin r).kind v
      (origin r).bank (origin r).first (origin r).height (origin r).row))
  cases h : s.pads[atWire]? with
  | none => rfl
  | some p =>
    cases p with
    | none => rfl
    | some key =>
      have hLen : (nativePacketKey key).length ≠ 0 := by rw [nativePacketKey_length]; omega
      have hEmpty : (nativePacketKey key).isEmpty = false := by
        cases hk : nativePacketKey key with
        | nil => exact (hLen (by simp [hk])).elim
        | cons b tail => rfl
      simp [cvqcPrivate2_padCode,hEmpty]

theorem liveKeys_code {roles ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (origin : Fin roles → NativeRosterKeyOrigin v roster) :
    tup (List.ofFn (cczLiveKeys s.verifierState place origin)) = nativePacketKeys (s.live place origin) :=
  congrArg (tup ∘ List.ofFn) (funext (s.live_verifierState place origin))

def writePads {roles : ℕ} (s : NativeCCZKeyState v) (indices : Fin roles → ℕ) (keys : RegisterKeys v roles) :
    NativeCCZKeyState v :=
  {s with pads := nativePadSlotsWrite indices (fun r => some (keys r)) s.pads}

theorem writePads_length {roles : ℕ} (s : NativeCCZKeyState v) (indices : Fin roles → ℕ) (keys : RegisterKeys v roles) :
    (s.writePads indices keys).pads.length = s.pads.length := by
  have hFold (rs : List (Fin roles)) (pads : List (Option (Pad (Positions v)))) :
      (rs.foldl (fun table r => table.set (indices r) (some (keys r))) pads).length = pads.length := by
    induction rs generalizing pads with
    | nil => rfl
    | cons r rest ih => rw [List.foldl_cons,ih,List.length_set]
  exact hFold (List.finRange roles) s.pads

/-- Reading a patched actual physical row gives its new typed pad, even
when the accepted preparation record still contains the original pad. -/
theorem writePads_live {roles ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (origin : Fin roles → NativeRosterKeyOrigin v roster)
    (keys : RegisterKeys v roles) (hLen : s.pads.length = ambient) (r : Fin roles) :
    (s.writePads (packetKeyAddress place (by positivity)) keys).live place origin r = keys r := by
  let positive : 0 < 3*7^v := by positivity
  let addr := packetKeyAddress place positive
  let updated := s.writePads addr keys
  have hFit : addr r < s.pads.length := by rw [hLen]; exact (place (r,⟨0,positive⟩)).isLt
  have hNext : addr r < updated.pads.length := by rw [writePads_length]; exact hFit
  have hAt : updated.pads[addr r]? = some (some (keys r)) := by
    rw [List.getElem?_eq_getElem hNext]
    exact congrArg some (nativePadSlotsWrite_read addr (packetKeyAddress_injective place positive) _ _ r hFit)
  change (updated.pads[addr r]?.getD none).getD _ = _
  rw [hAt]
  rfl

/-- The patch preserves every other live packet and its original fallback
record. This also applies to packets in a different native invocation. -/
theorem writePads_live_away {reads writes ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (origin : Fin reads → NativeRosterKeyOrigin v roster)
    (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v writes)
    (hLen : s.pads.length = ambient) (r : Fin reads)
    (hAway : ∀ w, packetKeyAddress write (by positivity) w ≠ packetKeyAddress read (by positivity) r) :
    (s.writePads (packetKeyAddress write (by positivity)) keys).live read origin r = s.live read origin r := by
  let positive : 0 < 3*7^v := by positivity
  let addr := packetKeyAddress read positive r
  let slots := packetKeyAddress write positive
  let updated := s.writePads slots keys
  have hFit : addr < s.pads.length := by rw [hLen]; exact (read (r,⟨0,positive⟩)).isLt
  have hNext : addr < updated.pads.length := by rw [writePads_length]; exact hFit
  have hAt : updated.pads[addr]? = s.pads[addr]? := by
    rw [List.getElem?_eq_getElem hNext,List.getElem?_eq_getElem hFit]
    exact congrArg some (nativePadSlotsWrite_retains slots _ _ addr hFit hAway)
  change (updated.pads[addr]?.getD none).getD _ = (s.pads[addr]?.getD none).getD _
  rw [hAt]

theorem writePads_verifierState {roles : ℕ} (s : NativeCCZKeyState v) (indices : Fin roles → ℕ) (keys : RegisterKeys v roles) :
    (s.writePads indices keys).verifierState =
      {s.verifierState with pads := nativePadStoreWrite indices (fun r => nativePacketKey (keys r)) s.verifierState.pads} := by
  have hFold (rs : List (Fin roles)) (pads : List (Option (Pad (Positions v)))) :
      (rs.foldl (fun table r => table.set (indices r) (some (keys r))) pads).map cvqcPrivate2_padCode =
        rs.foldl (fun table r => table.set (indices r) (nativePacketKey (keys r))) (pads.map cvqcPrivate2_padCode) := by
    induction rs generalizing pads with
    | nil => rfl
    | cons r rest ih => rw [List.foldl_cons,List.foldl_cons,ih,List.map_set]; rfl
  change NativeCCZVerifierState.mk _ s.controls = NativeCCZVerifierState.mk _ s.controls
  exact congrArg (fun p => NativeCCZVerifierState.mk p s.controls) (hFold (List.finRange roles) s.pads)

def writeControl (s : NativeCCZKeyState v) (i : ℕ) (bits : Str) : NativeCCZKeyState v :=
  {s with controls := s.controls.set i bits}

theorem writeControl_verifierState (s : NativeCCZKeyState v) (i : ℕ) (bits : Str) :
    (s.writeControl i bits).verifierState = {s.verifierState with controls := s.verifierState.controls.set i bits} := rfl

theorem verifierState_fits (s : NativeCCZKeyState v) (wires nodes : ℕ) (hp : s.pads.length = wires)
    (hc : s.controls.length = 42*nodes) (hWidth : ∀ c ∈ s.controls,c.length ≤ 2) :
    s.verifierState.Fits wires nodes (3*7^v) := by
  refine ⟨by simpa [verifierState] using hp,hc,?_,hWidth⟩
  intro k hk
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hk
  cases p with
  | none => simp [cvqcPrivate2_padCode]
  | some p => exact (nativePacketKey_length p).le

end NativeCCZKeyState

/-- Apply a decoded typed pad patch and maintain the exact serialized
state consumed by every later command and reply. -/
theorem nativeCCZApplyTypedPatch_polytime {reads writes : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster)
      (state : NativeCCZKeyState v) (context : Str) (patch : Option (RegisterKeys v writes)), state.pads.length = ambient →
      check (tup [context,nativePacketKeys (state.live read readOrigin),nativePacketKeys (state.live write writeOrigin)]) =
        encOpt (patch.map nativePacketKeys) →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin write writeOrigin,context,state.verifierState.code]) =
        encOpt (patch.map fun keys => (state.writePads (packetKeyAddress write (by positivity)) keys).verifierState.code) := by
  obtain ⟨f,hf,h⟩ := nativeCCZApplyUsePatch_polytime (reads := reads) (writes := writes) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster read readOrigin write writeOrigin state context patch hLen hAt
  let keys (a : RegisterKeys v writes) (r : Fin writes) := nativePacketKey (a r)
  have hRead := state.liveKeys_code read readOrigin
  have hWrite := state.liveKeys_code write writeOrigin
  have hLength : state.verifierState.pads.length = ambient := by simpa [NativeCCZKeyState.verifierState] using hLen
  have hResult := h read readOrigin write writeOrigin state.verifierState context (patch.map keys) hLength (by
    rw [hRead,hWrite,hAt,Option.map_map]
    rfl)
  rw [hResult,Option.map_map]
  cases patch with
  | none => rfl
  | some a =>
    rw [Option.map_some,Option.map_some,state.writePads_verifierState]
    rfl

/-- A decoded native control stores exactly the two private/public bits
on its original chronological cell. -/
theorem nativeCCZApplyTypedControl_polytime {reads : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (retired : Fin 0 × Fin (3*7^v) ↪ Fin ambient) (noWrites : Fin 0 → NativeRosterKeyOrigin v roster)
      (state : NativeCCZKeyState v) (context : Str) (cell : ℕ) (control : Option (Bool × Bool)), state.pads.length = ambient →
      cell < state.controls.length →
      check (tup [context,nativePacketKeys (state.live read readOrigin)]) = encOpt (control.map fun bits => [bits.1,bits.2]) →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin retired noWrites,context,state.verifierState.code,unary cell]) =
        encOpt (control.map fun bits => (state.writeControl cell [bits.1,bits.2]).verifierState.code) := by
  obtain ⟨f,hf,h⟩ := nativeCCZApplyControlPatch_polytime (reads := reads) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster read readOrigin retired noWrites state context cell control hLen hCell hAt
  have hKeys := state.liveKeys_code read readOrigin
  have hLength : state.verifierState.pads.length = ambient := by simpa [NativeCCZKeyState.verifierState] using hLen
  have hResult := h read readOrigin retired noWrites state.verifierState context cell
    (control.map fun bits => [bits.1,bits.2]) hLength hCell (by rwa [hKeys])
  rw [hResult,Option.map_map]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZTypedUseSteps


set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval GardenHose CCZInjection

/-- Physical read and write placements together with the original keys of
those same selected packet rows. -/
structure NativeCCZPlacedUse (v reads writes ambient : ℕ) (roster : List Str) where
  read : Fin reads × Fin (3*7^v) ↪ Fin ambient
  write : Fin writes × Fin (3*7^v) ↪ Fin ambient
  readOrigin : Fin reads → NativeRosterKeyOrigin v roster
  writeOrigin : Fin writes → NativeRosterKeyOrigin v roster

namespace NativeCCZPlacedUse

variable {v reads writes ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads writes ambient roster)

def code : Str := cczPlacedKeyContext P.read P.readOrigin P.write P.writeOrigin

def input (context : Str) (s : NativeCCZKeyState v) : Str :=
  tup [unary (3*7^v),tup roster,P.code,context,s.verifierState.code]

def controlInput (context : Str) (s : NativeCCZKeyState v) (index : ℕ) : Str :=
  tup [unary (3*7^v),tup roster,P.code,context,s.verifierState.code,unary index]

noncomputable def readKeys (s : NativeCCZKeyState v) : RegisterKeys v reads := s.live P.read P.readOrigin

noncomputable def writeKeys (s : NativeCCZKeyState v) : RegisterKeys v writes := s.live P.write P.writeOrigin

def applyPatch (state : NativeCCZKeyState v) (patch : Option (RegisterKeys v writes)) : Option (NativeCCZKeyState v) :=
  patch.map (state.writePads (packetKeyAddress P.write (by positivity)))

end NativeCCZPlacedUse

noncomputable def nativeCCZAuthenticatedHKeys {v reads : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v reads)
    (a b : Fin reads) (output : Pad (Positions v)) (raw : Str) : Option (RegisterKeys v 1) :=
  if 2*(3*7^v) ≤ raw.length then
    (decodeBell v π (keys a) (keys b) (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)).map
      fun bits _ => absorbLogicalFrame π output bits.1 bits.2
  else none

noncomputable def nativeCCZAuthenticatedControlledKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 16) (outputs : RegisterKeys v 5) (raw : Str) (decoded : Bool) : Option (RegisterKeys v 5) :=
  if 16*(3*7^v) ≤ raw.length then
    (decodeBellPairs v 8 π (fun j => keys (bellReadAddressPair j 0)) (fun j => keys (bellReadAddressPair j 1))
      (nativeBellRawPair (fun i => raw.getD i.val false))).map fun labels =>
      let i := layerReports tracks (splitLayerLabels split labels).1
      let o := layerReports tracks (splitLayerLabels split labels).2
      let ready := updateOutputKeys tracks π (fun j : Fin 4 => outputs j.castSucc) (gadgetOutputFrames cnotFrameUpdate decoded i o)
      let correction := nativeCCZPauliCorrection g decoded
      fun j => if h : j.val < 4 then ready ⟨j.val,h⟩ else absorbLogicalFrame π (outputs 4) correction.1 correction.2
  else none

noncomputable def nativeCCZAuthenticatedControl {v : ℕ} (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (key : Pad (Positions v)) (raw : Str) (order : Bool) : Option (Bool × Bool) :=
  if 3*7^v ≤ raw.length then
    (B.decode v π key (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0)).map fun c => (c,xor c order)
  else none

/-- Process the actual H reply after its native command's prelude. The
retained resource row receives the decoded logical frame. -/
theorem nativeCCZUseHadamardStep_polytime (reads : ℕ) (a b : Fin reads) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads 1 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (decoded order : Bool),
      s.pads.length = ambient →
      f (P.input (cczUseReplyContext π raw decoded order) s) =
        encOpt ((P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) a b (P.writeKeys s 0) raw)).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZUseHadamardReply_polytime reads a b
  obtain ⟨f,hf,h⟩ := nativeCCZApplyTypedPatch_polytime (reads := reads) (writes := 1) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw decoded order hLen
  let context := cczUseReplyContext π raw decoded order
  let patch := nativeCCZAuthenticatedHKeys π (P.readKeys s) a b (P.writeKeys s 0) raw
  have hWrite : P.writeKeys s = ![P.writeKeys s 0] := by funext r; fin_cases r; rfl
  have hCheckAt : check (tup [context,nativePacketKeys (P.readKeys s),nativePacketKeys (P.writeKeys s)]) =
      encOpt (patch.map nativePacketKeys) := by
    have hc' := hc π (P.readKeys s) (P.writeKeys s 0) raw decoded order
    rw [← hWrite] at hc'
    rw [hc']
    unfold patch nativeCCZAuthenticatedHKeys
    split
    · rw [Option.map_map]
      rfl
    · rfl
  have hStep := h P.read P.readOrigin P.write P.writeOrigin s context patch hLen hCheckAt
  change f (P.input context s) = encOpt ((P.applyPatch s patch).map _) at ⊢
  change f (P.input context s) = _ at hStep
  rw [hStep]
  simp only [NativeCCZPlacedUse.applyPatch,Option.map_map,Function.comp_def]

theorem nativeCCZUseControlledStep_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v 16 5 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (decoded order : Bool),
      s.pads.length = ambient →
      f (P.input (cczUseReplyContext π raw decoded order) s) =
        encOpt ((P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks g π
          (P.readKeys s) (P.writeKeys s) raw decoded)).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZUseControlledReply_polytime split tracks g
  obtain ⟨f,hf,h⟩ := nativeCCZApplyTypedPatch_polytime (reads := 16) (writes := 5) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw decoded order hLen
  let context := cczUseReplyContext π raw decoded order
  let input := P.readKeys s
  let output := P.writeKeys s
  let patch := nativeCCZAuthenticatedControlledKeys split tracks g π input output raw decoded
  have hCheckAt : check (tup [context,nativePacketKeys input,nativePacketKeys output]) = encOpt (patch.map nativePacketKeys) := by
    rw [hc]
    unfold patch nativeCCZAuthenticatedControlledKeys
    split
    · unfold nativeControlledCNOTResult
      simp only [Option.map_map,Function.comp_def]
      apply congrArg encOpt
      apply congrArg (fun f => _root_.Option.map f _)
      funext labels
      have hOutput : (fun j : Fin 4 => output (Fin.castLE (by decide) j)) = (fun j : Fin 4 => output j.castSucc) := by
        funext j
        exact congrArg output (Fin.ext rfl)
      simp [nativePacketKeys,tup,List.append_assoc,hOutput]
    · rfl
  have hStep := h P.read P.readOrigin P.write P.writeOrigin s context patch hLen hCheckAt
  change f (P.input context s) = encOpt ((P.applyPatch s patch).map _) at ⊢
  change f (P.input context s) = _ at hStep
  rw [hStep]
  simp only [NativeCCZPlacedUse.applyPatch,Option.map_map,Function.comp_def]

theorem nativeCCZUseDirectStep_polytime (B : MeasurementBasis) (reads : ℕ) (measured : Fin reads) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads 0 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (index : ℕ),
      s.pads.length = ambient → index < s.controls.length →
      f (P.controlInput (cczUseReplyContext π raw decoded order) s index) =
        encOpt ((nativeCCZAuthenticatedControl B π (P.readKeys s measured) raw order).map fun bits =>
          (s.writeControl index [bits.1,bits.2]).verifierState.code) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZUseControlReply_polytime B reads measured
  obtain ⟨f,hf,h⟩ := nativeCCZApplyTypedControl_polytime (reads := reads) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw decoded order index hLen hIndex
  refine h P.read P.readOrigin P.write P.writeOrigin s (cczUseReplyContext π raw decoded order) index _ hLen hIndex ?_
  rw [hc]
  unfold nativeCCZAuthenticatedControl
  split
  · change nativeCCZControlCode order (B.decode v π (P.readKeys s measured)
      (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0)) = _
    cases B.decode v π (P.readKeys s measured) (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0) <;> rfl
  · rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZTypedStaticSteps


set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate4_nativeCCZApplyStaticPatch_polytime {reads writes : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads writes ambient roster)
      (s : NativeCCZKeyState v) (context : Str) (patch : Option (RegisterKeys v writes)), s.pads.length = ambient →
      check (tup [context,nativePacketKeys (P.readKeys s)]) = encOpt (patch.map nativePacketKeys) →
      f (P.input context s) = encOpt ((P.applyPatch s patch).map
        (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let adapted (w : Str) := check (tup [field 0 w,field 1 w])
  have hAdapted : PolyTimeComputable adapted := hCheck.comp ((hField 0).tup2 (hField 1))
  obtain ⟨f,hf,h⟩ := nativeCCZApplyTypedPatch_polytime (reads := reads) (writes := writes) hAdapted
  refine ⟨f,hf,?_⟩
  intro v ambient roster P s context patch hLen hAt
  let keys := nativePacketKeys (P.readKeys s)
  let output := nativePacketKeys (P.writeKeys s)
  have hAdaptedAt : adapted (tup [context,keys,output]) = encOpt (patch.map nativePacketKeys) := by
    let w := tup [context,keys,output]
    change check (tup [field 0 w,field 1 w]) = _
    rw [show field 0 w = context from hF 0 ![context,keys,output],show field 1 w = keys from hF 1 ![context,keys,output]]
    exact hAt
  have hRun := h P.read P.readOrigin P.write P.writeOrigin s context patch hLen hAdaptedAt
  change f (P.input context s) = _ at hRun
  rw [hRun]
  simp only [NativeCCZPlacedUse.applyPatch,Option.map_map,Function.comp_def]

/-- The outer encoder and decoder transport the actual physical packet
keys. Their gate-only command returns no bits used by the verifier. -/
theorem nativeCCZStaticCliffordStep_polytime {update : ∀ v, RegisterKeys v 42 → RegisterKeys v 42}
    (hUpdate : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ {v : ℕ} (keys : RegisterKeys v 42),
      f (tup [unary (3*7^v),nativePacketKeys keys]) = nativePacketKeys (update v keys)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v 42 42 ambient roster)
        (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str), s.pads.length = ambient →
        f (P.input (cczStaticReplyContext π raw) s) =
          encOpt ((P.applyPatch s (some (update v (P.readKeys s)))).map
            (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := @nativeCCZStaticCliffordReply_polytime update hUpdate
  obtain ⟨f,hf,h⟩ := cvqcPrivate4_nativeCCZApplyStaticPatch_polytime (reads := 42) (writes := 42) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw hLen
  let newKeys := update v (P.readKeys s)
  let context := cczStaticReplyContext π raw
  have hc' : check (tup [context,nativePacketKeys (P.readKeys s)]) = encOpt ((some newKeys).map nativePacketKeys) :=
    hc π (P.readKeys s) raw
  exact h P s context (some newKeys) hLen hc'

open Classical in
noncomputable def nativeCCZAuthenticatedSyndromeKeys {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 78) (raw : Str) : Option (RegisterKeys v 42) :=
  if 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
      (syndromeRawPackets (fun i => raw.getD i.val false)) then some (syndromeDataKeys (runSyndromeKeys keys)) else none

/-- Check all original syndrome ancillas and keep the post-CNOT masks
for the 42 surviving data packets on acceptance. -/
theorem nativeCCZStaticSyndromeStep_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v 78 42 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str), s.pads.length = ambient →
      f (P.input (cczStaticReplyContext π raw) s) =
        encOpt ((P.applyPatch s (nativeCCZAuthenticatedSyndromeKeys π (P.readKeys s) raw)).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZStaticSyndromeReply_polytime
  obtain ⟨f,hf,h⟩ := cvqcPrivate4_nativeCCZApplyStaticPatch_polytime (reads := 78) (writes := 42) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw hLen
  refine h P s (cczStaticReplyContext π raw) _ hLen ?_
  rw [hc]
  unfold nativeCCZAuthenticatedSyndromeKeys
  split <;> rfl

/-- A decoder H has two measured input packets and one actual surviving
resource packet. Only that recipient's pad changes on acceptance. -/
theorem nativeCCZStaticHadamardStep_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v 3 1 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str), s.pads.length = ambient →
      f (P.input (cczStaticReplyContext π raw) s) =
        encOpt ((P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) 0 1 (P.readKeys s 2) raw)).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZStaticHadamardReply_polytime
  obtain ⟨f,hf,h⟩ := cvqcPrivate4_nativeCCZApplyStaticPatch_polytime (reads := 3) (writes := 1) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw hLen
  refine h P s (cczStaticReplyContext π raw) _ hLen ?_
  rw [hc]
  unfold nativeCCZAuthenticatedHKeys
  split
  · rw [Option.map_map]
    rfl
  · rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestStatic


set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

private theorem cvqcPrivate5_getD_originalReport {n : ℕ} (raw : Qubits n) (padding : Str) :
    (fun i : Fin n => (List.ofFn raw ++ padding).getD i.val false) = raw := by
  funext i
  have hi : i.val < (List.ofFn raw).length := by simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem_ofFn]
  rfl

/-- The runtime's strict syndrome guard reads the original native report and
returns precisely the surviving authenticated pad table. -/
theorem nativeCCZAuthenticatedSyndromeKeys_original {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 78) (raw : Qubits (36*(3*7^v))) (padding : Str) :
    let next := runSyndromeKeys keys
    nativeCCZAuthenticatedSyndromeKeys π keys (List.ofFn raw ++ padding) =
      if zeroSyndromeAccepted v π (syndromeReportKeys next) (syndromeRawPackets raw) then some (syndromeDataKeys next) else none := by
  intro next
  unfold nativeCCZAuthenticatedSyndromeKeys
  have hLen : 36*(3*7^v) ≤ (List.ofFn raw ++ padding).length := by simp
  rw [cvqcPrivate5_getD_originalReport]
  simp only [hLen,true_and]
  rfl

/-- The actual strict H guard updates the supplied recipient using the same
original raw Bell label used by the honest amplitude factor. -/
theorem nativeCCZAuthenticatedHKeys_original {v reads : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v reads)
    (a b : Fin reads) (output : Pad (Positions v)) (raw : Qubits (2*(3*7^v))) (padding : Str) :
    nativeCCZAuthenticatedHKeys π keys a b output (List.ofFn raw ++ padding) =
      (decodeBell v π (keys a) (keys b) (nativeBellRawPair (pairs := 1) raw 0)).map
        (fun bits _ => absorbLogicalFrame π output bits.1 bits.2) := by
  unfold nativeCCZAuthenticatedHKeys
  have hLen : 2*(3*7^v) ≤ (List.ofFn raw ++ padding).length := by simp
  have hData : (fun i : Fin ((1*2)*(3*7^v)) => (List.ofFn raw ++ padding).getD i.val false) = raw :=
    cvqcPrivate5_getD_originalReport raw padding
  rw [if_pos hLen,hData]

namespace CCZGlobalPreparationLayout

/-- The literal round-zero encoder prepares the three joint outer
codespaces from the original authenticated plus and zero packets. -/
theorem outerEncoderEval_honest {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (η : AmbientPacketReference (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) → ℂ) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let φ := fun a r => initializeThreeOuterBlocks η (transversalBasis a) r
    let ψ := fun a r => encodeThree (fun _ r => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η r) (transversalBasis a) r
    P.roundEval split tracks node member ⟨0,by decide⟩ = nativeOuterEncoderEval place ∧
      runLayered (nativeOuterEncoderEval place).circ (ambientPacketState place (encodeRegister v 42 π keys φ)) =
        ambientPacketState place (encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys) ψ) := by
  intro place φ ψ
  refine ⟨rfl,?_⟩
  exact (nativeOuterEncoderEval_run place _).trans (congrArg (ambientPacketState place) (prepareThreeOuterCipher π keys η))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeParallelUseInput


set_option autoImplicit false
set_option maxRecDepth 4300
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The six incoming ciphertexts of all fourteen uses occupy distinct
physical packets. The first three of each use are the actual retained
child output, and the last three are the outer encoder's data. -/
def parallelUseInput : Fin 14 × Fin 6 ↪ CCZTreePacket depth where
  toFun x := node.useInputPacket member x.1 x.2
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    have hLeft (r : Fin 3) (q : Fin 14) : node.useInputPacket member q (E (.inl r)) = node.childPacket member q r := by
      change (match E.symm (E (.inl r)) with
        | .inl t => node.childPacket member q t
        | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t q)) = _
      rw [Equiv.symm_apply_apply]
    have hRight (r : Fin 3) (q : Fin 14) : node.useInputPacket member q (E (.inr r)) = .inr (node,CCZNodeAuxPacket.outer r q) := by
      change (match E.symm (E (.inr r)) with
        | .inl t => node.childPacket member q t
        | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t q)) = _
      rw [Equiv.symm_apply_apply]
    obtain ⟨a,rfl⟩ := E.surjective a
    obtain ⟨b,rfl⟩ := E.surjective b
    change node.useInputPacket member i (E a) = node.useInputPacket member j (E b) at h
    rcases a with r | r <;> rcases b with s | s
    · rw [hLeft,hLeft] at h
      have he : (i,r) = (j,s) := node.childPacket_injective member h
      exact Prod.ext (congrArg (Prod.fst : Fin 14 × Fin 3 → Fin 14) he)
        (congrArg (fun t : Fin 3 => E (.inl t)) (congrArg Prod.snd he))
    · rw [hLeft,hRight] at h
      exact (node.childPacket_ne_fresh member i r _ h).elim
    · rw [hRight,hLeft] at h
      exact (node.childPacket_ne_fresh member j s _ h.symm).elim
    · rw [hRight,hRight] at h
      have he := Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj h))
      exact Prod.ext (congrArg (Prod.snd : Fin 3 × Fin 14 → Fin 14) he)
        (congrArg (fun t : Fin 3 => E (.inr t)) (congrArg Prod.fst he))

theorem parallelUseInput_magic (i : Fin 14) (r : Fin 3) :
    node.parallelUseInput member (i,r.castAdd 3) = node.childPacket member i r := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (E (.inl r)) with
    | .inl t => node.childPacket member i t
    | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t i)) = _
  rw [Equiv.symm_apply_apply]

/-- The second half of each local use's input comes directly from the three
outer-code blocks at that coordinate. -/
theorem parallelUseInput_encoded (i : Fin 14) (r : Fin 3) :
    node.parallelUseInput member (i,r.natAdd 3) = cczEncoderPacket node (transversalAddress i r) := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (E (.inr r)) with
    | .inl t => node.childPacket member i t
    | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t i)) =
    Sum.inr (node,CCZNodeAuxPacket.outer ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (finProdFinEquiv (r,i))).1
      ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (finProdFinEquiv (r,i))).2)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- One joint placement of every incoming ciphertext in the complete
fourteen-use layer, before consuming any fresh gadget resource. -/
noncomputable def parallelUseInputPlace : Fin 84 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (finProdFinEquiv.symm.toEmbedding.trans (node.parallelUseInput member)) P.place

theorem parallelUseInputPlace_at (i : Fin 14) (r : Fin 6) (j : Fin (3*7^v)) :
    P.parallelUseInputPlace node member (finProdFinEquiv (i,r),j) = P.useInput node member i (r,j) := by
  change P.place (node.parallelUseInput member (finProdFinEquiv.symm (finProdFinEquiv (i,r))),j) = _
  rw [Equiv.symm_apply_apply]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeUseBankSeparation


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation

/-- Original auxiliary slots of one injection. Both controlled members
occupy their own distinct slots even though only one is later addressed. -/
abbrev UseBankAux := (Fin 4 × Fin 2) ⊕ ((Fin 3 × GadgetEndpoint 2) ⊕ (Fin 3 × Fin 2))

abbrev UseBankPacket := Fin 6 ⊕ UseBankAux

private def cvqcPrivate7_useBankAuxPacket (i : Fin 14) : UseBankAux → CCZNodeAuxPacket
  | .inl (g,s) => CCZNodeAuxPacket.useH i g s
  | .inr (.inl (g,e)) => CCZNodeAuxPacket.gadget i g e
  | .inr (.inr (g,s)) => CCZNodeAuxPacket.lower i g s

private theorem cvqcPrivate7_useBankAuxPacket_ne_outer (i : Fin 14) (a : UseBankAux) (r : Fin 3) (j : Fin 14) :
    cvqcPrivate7_useBankAuxPacket i a ≠ CCZNodeAuxPacket.outer r j := by
  rcases a with ⟨a,b⟩ | (⟨a,b⟩ | ⟨a,b⟩) <;> (intro h; cases h)

private theorem cvqcPrivate7_useBankAuxPacket_injective : Function.Injective (fun x : Fin 14 × UseBankAux => cvqcPrivate7_useBankAuxPacket x.1 x.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change cvqcPrivate7_useBankAuxPacket i a = cvqcPrivate7_useBankAuxPacket j b at h
  rcases a with ⟨g,s⟩ | (⟨g,e⟩ | ⟨g,s⟩) <;>
    rcases b with ⟨k,t⟩ | (⟨k,e'⟩ | ⟨k,t⟩)
  · change CCZNodeAuxPacket.useH i g s = CCZNodeAuxPacket.useH j k t at h
    simp only [CCZNodeAuxPacket.useH,CCZNodeAuxPacket.hadamard,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
    have he : (i,g) = (j,k) := Sum.inl.inj (CCZNodeAuxPacket.hadamardRoster.injective h.1)
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × Fin 4 → Fin 14) he)
      (congrArg Sum.inl (Prod.ext (congrArg Prod.snd he) h.2))
  · cases h
  · cases h
  · cases h
  · have he : (i,g,e) = (j,k,e') := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × (Fin 3 × GadgetEndpoint 2) → Fin 14) he)
      (congrArg (fun t : Fin 3 × GadgetEndpoint 2 => (Sum.inr (Sum.inl t) : UseBankAux)) (congrArg Prod.snd he))
  · cases h
  · cases h
  · cases h
  · have he : (i,g,s) = (j,k,t) := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × (Fin 3 × Fin 2) → Fin 14) he)
      (congrArg (fun t : Fin 3 × Fin 2 => (Sum.inr (Sum.inr t) : UseBankAux)) (congrArg Prod.snd he))

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The full original packet bank of a single invocation: the six incoming
packets and every preallocated resource, including both branch alternatives. -/
def useBankPacket (i : Fin 14) : UseBankPacket → CCZTreePacket depth
  | .inl r => node.useInputPacket member i r
  | .inr a => .inr (node,cvqcPrivate7_useBankAuxPacket i a)

private theorem cvqcPrivate7_useInput_ne_useAux (i j : Fin 14) (r : Fin 6) (a : UseBankAux) :
    node.useInputPacket member i r ≠ .inr (node,cvqcPrivate7_useBankAuxPacket j a) := by
  intro h
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm r with
      | .inl s => node.childPacket member i s
      | .inr s => Sum.inr (node,CCZNodeAuxPacket.outer s i)) = .inr (node,cvqcPrivate7_useBankAuxPacket j a) at h
  cases hr : E.symm r with
  | inl s => exact node.childPacket_ne_fresh member i s _ (by simpa only [hr] using h)
  | inr s =>
    rw [hr] at h
    exact cvqcPrivate7_useBankAuxPacket_ne_outer j a s i (congrArg Prod.snd (Sum.inr.inj h.symm))

theorem useBankPacket_injective : Function.Injective (fun x : Fin 14 × UseBankPacket => node.useBankPacket member x.1 x.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change node.useBankPacket member i a = node.useBankPacket member j b at h
  rcases a with r | a <;> rcases b with s | b
  · have he : (i,r) = (j,s) := (node.parallelUseInput member).injective h
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × Fin 6 → Fin 14) he)
      (congrArg Sum.inl (congrArg Prod.snd he))
  · exact (node.cvqcPrivate7_useInput_ne_useAux member i j r b h).elim
  · exact (node.cvqcPrivate7_useInput_ne_useAux member j i s a h.symm).elim
  · have he : (i,a) = (j,b) := cvqcPrivate7_useBankAuxPacket_injective (congrArg Prod.snd (Sum.inr.inj h))
    exact Prod.ext (congrArg (Prod.fst : Fin 14 × UseBankAux → Fin 14) he)
      (congrArg Sum.inr (congrArg Prod.snd he))

theorem readRole_mem_useBank (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    node.readRole member split tracks i s r ∈ Set.range (node.useBankPacket member i) := by
  let property (x : CCZResolvedUsePacket) := node.resolveUseAddress member i x ∈ Set.range (node.useBankPacket member i)
  have hIncoming (r : Fin 6) : property (.inl r) := ⟨.inl r,rfl⟩
  have hH (g : Fin 4) (e : Fin 2) : property (.inr (CCZNodeAuxPacket.useH i g e)) := ⟨.inr (.inl (g,e)),rfl⟩
  have hG (g : Fin 3) (e : GadgetEndpoint 2) : property (.inr (CCZNodeAuxPacket.gadget i g e)) := ⟨.inr (.inr (.inl (g,e))),rfl⟩
  have hL (g : Fin 3) (e : Fin 2) : property (.inr (CCZNodeAuxPacket.lower i g e)) := ⟨.inr (.inr (.inr (g,e))),rfl⟩
  exact cczUseReadRole_cases split tracks (member node) i property hIncoming hH hG hL s r

/-- The original packet identity of each command role in the whole bank.
The same chart applies when earlier raw reports select the other member. -/
noncomputable def useReadBankRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : Fin (cczUseReadRoleCount s) ↪ UseBankPacket where
  toFun r := Classical.choose (node.readRole_mem_useBank member split tracks i s r)
  inj' := by
    intro a b h
    have ha := Classical.choose_spec (node.readRole_mem_useBank member split tracks i s a)
    have hb := Classical.choose_spec (node.readRole_mem_useBank member split tracks i s b)
    exact (node.readRole member split tracks i s).injective (ha.symm.trans ((congrArg (node.useBankPacket member i) h).trans hb))

theorem useReadBankRole_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    node.useBankPacket member i (node.useReadBankRole member split tracks i s r) = node.readRole member split tracks i s r :=
  Classical.choose_spec (node.readRole_mem_useBank member split tracks i s r)

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

noncomputable def useBankWires (i : Fin 14) : Set (Fin ambient) :=
  Set.range (fun p : UseBankPacket × Fin (3*7^v) => P.place (node.useBankPacket member i p.1,p.2))

/-- Other invocations' reports and resources can stay entangled without
being overwritten or measured by the current invocation. -/
theorem useBankWires_disjoint {i j : Fin 14} (h : i ≠ j) : Disjoint (P.useBankWires node member i) (P.useBankWires node member j) := by
  rw [Set.disjoint_left]
  rintro wire ⟨⟨a,r⟩,ha⟩ ⟨⟨b,s⟩,hb⟩
  have he : (i,a) = (j,b) := node.useBankPacket_injective member (congrArg Prod.fst (P.place.injective (ha.trans hb.symm)))
  exact h (congrArg Prod.fst he)

theorem useReadPlace_mem_useBank (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) (j : Fin (3*7^v)) :
    P.useReadPlace node member split tracks i s (r,j) ∈ P.useBankWires node member i := by
  obtain ⟨a,ha⟩ := node.readRole_mem_useBank member split tracks i s r
  exact ⟨(a,j),congrArg (fun x => P.place (x,j)) ha⟩

/-- Each actual gate wire is a column of one of the command's original
packet operands, including the two prelude groups. -/
theorem useEval_support_role (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10)
    (g : Instr ambient) (hg : g ∈ (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s)
      (P.useReadPlace node member split tracks i s)).circ.flatten) (j : Fin ambient) (hj : j ∈ g.support) :
    ∃ r k, P.useReadPlace node member split tracks i s (r,k) = j := by
  let q := P.useReadPlace node member split tracks i s
  change g ∈ (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q).circ.flatten at hg
  rw [packetCliffordEval_circuit] at hg
  obtain ⟨L,hL,hGate⟩ := List.mem_flatten.mp hg
  obtain ⟨op,_,hOp⟩ := List.mem_flatMap.mp hL
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hOp
  rcases List.mem_singleton.mp hGate with rfl
  have he : (Steane.embedInstr (op.operands.trans (placedPacketColumn q k)) op.instruction).support =
      op.instruction.support.map (op.operands.trans (placedPacketColumn q k)) := by
    cases op.instruction <;> simp [Steane.embedInstr,Instr.support]
  rw [he] at hj
  obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp hj
  exact ⟨op.operands r,k,rfl⟩

/-- All actual gates of all ten cuts at an invocation are confined to its
one original wire bank, for every adaptive member choice. -/
theorem useEval_support (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10)
    (g : Instr ambient) (hg : g ∈ (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s)
      (P.useReadPlace node member split tracks i s)).circ.flatten) (j : Fin ambient) (hj : j ∈ g.support) :
    j ∈ P.useBankWires node member i := by
  obtain ⟨r,k,rfl⟩ := P.useEval_support_role node member split tracks i s g hg j hj
  exact P.useReadPlace_mem_useBank node member split tracks i s r k

/-- The original reply list is contained in the same invocation bank. -/
theorem useEval_reports (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) (j : Fin ambient)
    (hj : j ∈ (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s)
      (P.useReadPlace node member split tracks i s)).outW) : j ∈ P.useBankWires node member i := by
  change j ∈ (cczUseReadWord s).flatMap (fun r => List.ofFn fun k : Fin (3*7^v) =>
    P.useReadPlace node member split tracks i s (r,k)) at hj
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp hj
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
  exact P.useReadPlace_mem_useBank node member split tracks i s r k

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeUseBankSemantics


set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

private def PacketGate.cvqcPrivate8_relocate {n m : ℕ} (e : Fin n ↪ Fin m) (g : PacketGate n) : PacketGate m :=
  ⟨g.width,g.operands.trans e,g.instruction⟩

private def CipherPacketGate.cvqcPrivate8_relocate {n m : ℕ} (e : Fin n ↪ Fin m) : CipherPacketGate n → CipherPacketGate m
  | .cnot g => .cnot (g.trans e)
  | .hadamard i => .hadamard (e i)

private theorem cvqcPrivate8_relocate_placed {n m : ℕ} (e : Fin n ↪ Fin m) (g : CipherPacketGate n) :
    (g.cvqcPrivate8_relocate e).placed = PacketGate.cvqcPrivate8_relocate e g.placed := by
  cases g <;> rfl

private theorem cvqcPrivate8_packetCliffordEval_relocate {n m width ambient : ℕ} (e : Fin n ↪ Fin m)
    (q : Fin m × Fin width ↪ Fin ambient) (ops : List (PacketGate n)) (reads : List (Fin n)) :
    packetCliffordEval ops reads ((e.prodMap (Function.Embedding.refl _)).trans q) =
      packetCliffordEval (ops.map (PacketGate.cvqcPrivate8_relocate e)) (reads.map e) q := by
  simp only [packetCliffordEval,List.flatMap_map]
  rfl

/-- Lift the original grouped cipher gates to an arbitrary wider bank. -/
def cczUseCipherWordPlaced {m : ℕ} (s : Fin 10) (e : Fin (cczUseReadRoleCount s) ↪ Fin m) :
    List (CipherPacketGate m) :=
  (cczUseCipherWord s).map (CipherPacketGate.cvqcPrivate8_relocate e)

theorem cczUseEval_relabel {m width ambient : ℕ} (s : Fin 10) (e : Fin (cczUseReadRoleCount s) ↪ Fin m)
    (q : Fin m × Fin width ↪ Fin ambient) :
    packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) ((e.prodMap (Function.Embedding.refl _)).trans q) =
      packetCliffordEval ((cczUseCipherWordPlaced s e).map CipherPacketGate.placed) ((cczUseReadWord s).map e) q := by
  rw [cvqcPrivate8_packetCliffordEval_relocate]
  congr 1
  unfold cczUseCipherWordPlaced
  rw [List.map_map,← cczUseCipherWord_placed s,List.map_map]
  apply List.map_congr_left
  intro g _
  exact (cvqcPrivate8_relocate_placed e g).symm

private noncomputable def cvqcPrivate8_bankPacketNumber : UseBankPacket ≃ Fin (Fintype.card UseBankPacket) := Fintype.equivFin _

/-- Coordinates of original incoming and auxiliary packets in the full
invocation bank. -/
noncomputable abbrev useBankPacketIndex : UseBankPacket ≃ Fin (Fintype.card UseBankPacket) := cvqcPrivate8_bankPacketNumber

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- The full physical chart of a single invocation, keeping both controlled
member banks and all future resources in its original physical coordinates. -/
noncomputable def useBankPlace : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets
    (cvqcPrivate8_bankPacketNumber.symm.toEmbedding.trans ⟨node.useBankPacket member i,fun a b h => by
      have hh : (i,a) = (i,b) := node.useBankPacket_injective member h
      exact congrArg Prod.snd hh⟩) P.place

theorem useBankPlace_mem (p : Fin (Fintype.card UseBankPacket) × Fin (3*7^v)) :
    P.useBankPlace node member i p ∈ P.useBankWires node member i :=
  ⟨(cvqcPrivate8_bankPacketNumber.symm p.1,p.2),rfl⟩

theorem useBankPlace_packet (a : UseBankPacket) (j : Fin (3*7^v)) :
    P.useBankPlace node member i (useBankPacketIndex a,j) = P.place (node.useBankPacket member i a,j) := by
  change P.place (node.useBankPacket member i (cvqcPrivate8_bankPacketNumber.symm (cvqcPrivate8_bankPacketNumber a)),j) = _
  rw [Equiv.symm_apply_apply]

/-- The full bank is fixed once its child outputs have been chosen. Current
member choices select gate and read operands within that same bank. -/
theorem useBankPlace_agrees (m' : CCZPublicMembers depth)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → member u = m' u) :
    P.useBankPlace node member i = P.useBankPlace node m' i := by
  apply Function.Embedding.ext
  rintro ⟨q,j⟩
  let p := cvqcPrivate8_bankPacketNumber.symm q
  change P.place (node.useBankPacket member i p,j) = P.place (node.useBankPacket m' i p,j)
  have h : node.useBankPacket member i p = node.useBankPacket m' i p := by
    cases p with
    | inl r => exact DFunLike.congr_fun (node.useInputPacket_agrees member m' i hEarlier) r
    | inr a => rfl
  rw [h]

noncomputable def useReadBankWires (s : Fin 10) : Fin (cczUseReadRoleCount s) ↪ Fin (Fintype.card UseBankPacket) :=
  (node.useReadBankRole member split tracks i s).trans cvqcPrivate8_bankPacketNumber.toEmbedding

theorem useReadPlace_eq_bank (s : Fin 10) : P.useReadPlace node member split tracks i s =
    (((useReadBankWires node member split tracks i s).prodMap (Function.Embedding.refl _)).trans
      (P.useBankPlace node member i)) := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change P.place (node.readRole member split tracks i s r,j) =
    P.place (node.useBankPacket member i (cvqcPrivate8_bankPacketNumber.symm (cvqcPrivate8_bankPacketNumber
      (node.useReadBankRole member split tracks i s r))),j)
  rw [Equiv.symm_apply_apply,node.useReadBankRole_eq]

/-- The compiler's read word, lifted to the fixed original bank chart. -/
noncomputable def useBankCipherWord (s : Fin 10) : List (CipherPacketGate (Fintype.card UseBankPacket)) :=
  cczUseCipherWordPlaced s (useReadBankWires node member split tracks i s)

theorem useEval_eq_bankEval (s : Fin 10) :
    packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s) =
      packetCliffordEval ((useBankCipherWord node member split tracks i s).map CipherPacketGate.placed)
        ((cczUseReadWord s).map (useReadBankWires node member split tracks i s)) (P.useBankPlace node member i) := by
  rw [P.useReadPlace_eq_bank node member split tracks i s]
  exact cczUseEval_relabel s (useReadBankWires node member split tracks i s) (P.useBankPlace node member i)

/-- The clock's actual invocation command agrees with its full-bank circuit. -/
theorem roundEval_use_eq_bankEval (s : Fin 10) (k : Fin cczDistillationNodeRounds)
    (h : cczDistillationRoundAt k = .use i s) :
    P.roundEval split tracks node member k =
      packetCliffordEval ((useBankCipherWord node member split tracks i s).map CipherPacketGate.placed)
        ((cczUseReadWord s).map (useReadBankWires node member split tracks i s)) (P.useBankPlace node member i) := by
  rw [CCZGlobalPreparationLayout.roundEval,h]
  exact P.useEval_eq_bankEval node member split tracks i s

/-- Each actual grouped injection command acts on the same complete
original bank. Other invocations and unused wires are arbitrary coherent
spectators, including when the current controlled member changes. -/
theorem useEval_bank_run (s : Fin 10)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference (P.useBankPlace node member i) → ℂ) :
    let q := P.useBankPlace node member i
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
    runLayered E.circ (ambientPacketState q φ) =
      ambientPacketState q (runPacketCipher (useBankCipherWord node member split tracks i s) φ) := by
  intro q E
  let F := packetCliffordEval ((useBankCipherWord node member split tracks i s).map CipherPacketGate.placed)
    ((cczUseReadWord s).map (useReadBankWires node member split tracks i s)) q
  have hE : E = F := P.useEval_eq_bankEval node member split tracks i s
  have he := EvalCircuit.restrictWires_congr (ambient := ambient) rfl rfl hE
  let ec : Layered ambient := E.circ
  let fc : Layered ambient := F.circ
  have hC : ec = fc := congrArg Prod.fst he
  change runLayered ec (ambientPacketState q φ) = _
  rw [hC]
  exact packetCliffordEval_run q _ _ φ

/-- The actual raw read of a packet is the same bank-basis coordinate. -/
theorem useEval_bank_report (s : Fin 10) (x : Qubits ambient) (r : Fin (cczUseReadWord s).length) :
    let place := P.useReadPlace node member split tracks i s
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place
    nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
      (ambientPacketBasis (P.useBankPlace node member i) x).1
        (useReadBankWires node member split tracks i s ((cczUseReadWord s).get r)) := by
  intro place E
  rw [packetCliffordEval_rawPacket]
  funext p
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  exact congrArg (fun j => packetBit (x j)) (congrFun (congrArg DFunLike.coe
    (P.useReadPlace_eq_bank node member split tracks i s)) ((cczUseReadWord s).get r,finProdFinEquiv p))

/-- A physical raw packet table for each of the ten original cuts. -/
abbrev UseBankReports (v : ℕ) := ∀ s : Fin 10, Fin (cczUseReadWord s).length → Report v

noncomputable def useProjectedCommand (raw : UseBankReports v) (s : Fin 10) (ψ : QState ambient) : QState ambient :=
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  fun x => if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
    runLayered E.circ ψ x else 0

noncomputable def useBankProjectedStep {Ref : Type*} (raw : UseBankReports v) (s : Fin 10)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ :=
  fun a t => if ∀ r, a (useReadBankWires node member split tracks i s ((cczUseReadWord s).get r)) = raw s r then
    runPacketCipher (useBankCipherWord node member split tracks i s) φ a t else 0

/-- Selecting the original bits in the actual command is precisely the same
projector on the whole-bank chart. -/
theorem useProjectedCommand_bank (raw : UseBankReports v) (s : Fin 10)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference (P.useBankPlace node member i) → ℂ) :
    let q := P.useBankPlace node member i
    P.useProjectedCommand node member split tracks i raw s (ambientPacketState q φ) =
      ambientPacketState q (useBankProjectedStep node member split tracks i raw s φ) := by
  intro q
  funext x
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let layers : Layered ambient := E.circ
  have hGate : runLayered layers (ambientPacketState q φ) =
      ambientPacketState q (runPacketCipher (useBankCipherWord node member split tracks i s) φ) :=
    P.useEval_bank_run node member split tracks i s φ
  have hRead (r : Fin (cczUseReadWord s).length) :
      nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
        (ambientPacketBasis q x).1 (useReadBankWires node member split tracks i s ((cczUseReadWord s).get r)) :=
    P.useEval_bank_report node member split tracks i s x r
  change (if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
    runLayered layers (ambientPacketState q φ) x else 0) = _
  simp only [hGate,hRead]
  rfl

/-- Compose the ten packet measurements on the original public schedule. -/
noncomputable def useProjectedPrefix (raw : UseBankReports v) (ψ : QState ambient) (n : Fin 11) : QState ambient :=
  Fin.induction ψ (fun s f => P.useProjectedCommand node member split tracks i raw s f) n

noncomputable def useBankProjectedPrefix {Ref : Type*} (raw : UseBankReports v)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ) (n : Fin 11) : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ :=
  Fin.induction φ (fun s f => useBankProjectedStep node member split tracks i raw s f) n

/-- A complete original invocation, with every actual raw word retained,
is the chronological product of its ten physical whole-bank operators. -/
theorem useProjectedPrefix_bank (raw : UseBankReports v)
    (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference (P.useBankPlace node member i) → ℂ)
    (n : Fin 11) :
    let q := P.useBankPlace node member i
    P.useProjectedPrefix node member split tracks i raw (ambientPacketState q φ) n =
      ambientPacketState q (useBankProjectedPrefix node member split tracks i raw φ n) := by
  intro q
  induction n using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useProjectedPrefix,useBankProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    exact P.useProjectedCommand_bank node member split tracks i raw s _

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedUseLayer


set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 2800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

private theorem cvqcPrivate9_packetCipher_reference {Ref Ref' : Type*} {v n : ℕ}
    (gates : List (CipherPacketGate n)) (f : RegisterBasis v n → Ref → ℂ) (q : Ref' → Ref) :
    runPacketCipher gates (fun a r => f a (q r)) = fun a r => runPacketCipher gates f a (q r) := by
  induction gates generalizing f with
  | nil => rfl
  | cons G gs ih =>
    simp only [runPacketCipher,List.foldl_cons]
    have hg : applyPacketGate G (fun a r => f a (q r)) = fun a r => applyPacketGate G f a (q r) := by
      cases G <;> rfl
    rw [hg]
    exact ih (applyPacketGate G f)

namespace CCZGlobalPreparationLayout

private theorem cvqcPrivate9_useBankProjectedPrefix_reference {Ref Ref' : Type*} {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (raw : UseBankReports v) (φ : RegisterBasis v (Fintype.card UseBankPacket) → Ref → ℂ)
    (q : Ref' → Ref) (endAt : Fin 11) :
    useBankProjectedPrefix node member split tracks i raw (fun a r => φ a (q r)) endAt =
      fun a r => useBankProjectedPrefix node member split tracks i raw φ endAt a (q r) := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useBankProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    unfold useBankProjectedStep
    rw [cvqcPrivate9_packetCipher_reference]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

/-- Replace one original invocation's basis coordinates while retaining all
previous raw outcomes, future resource banks, and unused physical wires. -/
noncomputable def replaceUseBank (i : Fin 14) (x : Qubits ambient)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) : Qubits ambient :=
  let q := ambientPacketBasis (P.useBankPlace node member i)
  q.symm (a,(q x).2)

theorem replaceUseBank_other (i j : Fin 14) (h : i ≠ j) (x : Qubits ambient)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    (ambientPacketBasis (P.useBankPlace node member j) (P.replaceUseBank node member i x a)).1 =
      (ambientPacketBasis (P.useBankPlace node member j) x).1 := by
  let q := P.useBankPlace node member i
  let r := P.useBankPlace node member j
  let y := P.replaceUseBank node member i x a
  have hy : ambientPacketBasis q y = (a,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  funext k p
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  have hr (p : Fin (Fintype.card UseBankPacket) × Fin (3*7^v)) : r p ∈ P.useBankWires node member j :=
    P.useBankPlace_mem node member j p
  have hq (p : Fin (Fintype.card UseBankPacket) × Fin (3*7^v)) : q p ∈ P.useBankWires node member i :=
    P.useBankPlace_mem node member i p
  let w : {w : Fin ambient // w ∉ Set.range q} := ⟨r (k,finProdFinEquiv p),fun ⟨b,hb⟩ =>
    (Set.disjoint_left.mp (P.useBankWires_disjoint node member h)) (hb ▸ hq b) (hr _)⟩
  have hRef := congrFun (congrArg Prod.snd hy) w
  exact congrArg packetBit hRef

/-- The ten projected commands in one bank commute with taking any fixed
physical spectator slice, including an entangled input with arbitrary
amplitudes on those coordinates. -/
theorem useProjectedPrefix_slice (i : Fin 14) (raw : UseBankReports v) (ψ : QState ambient)
    (x : Qubits ambient) (endAt : Fin 11) :
    P.useProjectedPrefix node member split tracks i raw ψ endAt x =
      useBankProjectedPrefix node member split tracks i raw
        (fun a (_ : Unit) => ψ (P.replaceUseBank node member i x a)) endAt
          (ambientPacketBasis (P.useBankPlace node member i) x).1 () := by
  let place := P.useBankPlace node member i
  let chart := ambientPacketBasis place
  let f (a : RegisterBasis v (Fintype.card UseBankPacket)) (r : AmbientPacketReference place) := ψ (chart.symm (a,r))
  have hin : ψ = ambientPacketState place f := (ambientPacketState_complete place ψ).symm
  have h := congrFun (P.useProjectedPrefix_bank node member split tracks i raw f endAt) x
  change P.useProjectedPrefix node member split tracks i raw (ambientPacketState place f) endAt x =
    useBankProjectedPrefix node member split tracks i raw f endAt (chart x).1 (chart x).2 at h
  calc
    _ = P.useProjectedPrefix node member split tracks i raw (ambientPacketState place f) endAt x := by rw [← hin]
    _ = useBankProjectedPrefix node member split tracks i raw f endAt (chart x).1 (chart x).2 := h
    _ = _ := ?_
  have hReference := cvqcPrivate9_useBankProjectedPrefix_reference node member split tracks i raw f (fun _ : Unit => (chart x).2) endAt
  exact (congrFun (congrFun hReference (chart x).1) ()).symm

/-- The public node clock address of the actual injection command. -/
def useNodeRound (i : Fin 14) (s : Fin 10) : Fin cczDistillationNodeRounds :=
  ⟨1+(finProdFinEquiv (i,s)).val,by
    have h := (finProdFinEquiv (i,s)).isLt
    unfold cczDistillationNodeRounds
    omega⟩

/-- The original node-clock command at one injection read, projected onto
its literal raw report. -/
noncomputable def projectNodeUse (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10)
    (ψ : QState ambient) : QState ambient :=
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let h : E.N = ambient := P.roundEval_wires split tracks node member (useNodeRound i s)
  fun x => if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v))
    (h.symm ▸ x)) r = raw i s r then
      runLayered (EvalCircuit.restrictWires E h).1 ψ x else 0

private theorem cvqcPrivate9_projectNodeUse_eq (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10) (ψ : QState ambient) :
    P.projectNodeUse node member split tracks raw i s ψ = P.useProjectedCommand node member split tracks i (raw i) s ψ := by
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let F := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  have he : E = F := by
    unfold E CCZGlobalPreparationLayout.roundEval
    rw [show cczDistillationRoundAt (useNodeRound i s) = .use i s from cczDistillationRoundAt_use i s]
    rfl
  have hE : E.N = ambient := P.roundEval_wires split tracks node member (useNodeRound i s)
  have hF : F.N = ambient := rfl
  have hGate : (EvalCircuit.restrictWires E hE).1 = (F.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr hE hF he)
  funext x
  let width := (cczUseReadWord s).length*(3*7^v)
  have hRead : HonestSourceEval.evalReport E width (hE.symm ▸ x) = HonestSourceEval.evalReport F width x :=
    EvalCircuit.evalReport_congr hE hF he width x
  change (if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E width (hE.symm ▸ x)) r = raw i s r then
    @runLayered ambient (EvalCircuit.restrictWires E hE).1 ψ x else 0) =
      (if ∀ r, nativeRawPacket (HonestSourceEval.evalReport F width x) r = raw i s r then
        @runLayered ambient F.circ ψ x else 0)
  rw [hRead,hGate]

/-- The node-clock product of all 140 native injection commands, ordered by
child and then by its ten original reads. -/
noncomputable def projectNodeUseLayer (raw : Fin 14 → UseBankReports v) (ψ : QState ambient) : QState ambient :=
  (List.finRange 14).foldl (fun φ i =>
    Fin.induction φ (fun s χ => P.projectNodeUse node member split tracks raw i s χ) (10 : Fin 11)) ψ

/-- Full physical injection layer on arbitrary entangled amplitudes as a
chronological product of independent whole-bank slices, with every
unmeasured and previously recorded coordinate retained. -/
theorem projectNodeUseLayer_slice (raw : Fin 14 → UseBankReports v) (ψ : QState ambient) :
    P.projectNodeUseLayer node member split tracks raw ψ =
      (List.finRange 14).foldl (fun φ i x =>
        useBankProjectedPrefix node member split tracks i (raw i)
          (fun a (_ : Unit) => φ (P.replaceUseBank node member i x a)) 10
            (ambientPacketBasis (P.useBankPlace node member i) x).1 ()) ψ := by
  unfold projectNodeUseLayer
  congr 1
  funext φ i x
  have h : ∀ j : Fin 11, Fin.induction φ (fun s χ => P.projectNodeUse node member split tracks raw i s χ) j =
      P.useProjectedPrefix node member split tracks i (raw i) φ j := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ s ih =>
      simp only [useProjectedPrefix,Fin.induction_succ] at ih ⊢
      rw [ih,P.cvqcPrivate9_projectNodeUse_eq node member split tracks raw i s]
  rw [h]
  exact P.useProjectedPrefix_slice node member split tracks i (raw i) φ x 10

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeUseWorking


set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation GardenHose

/-- Number of original injection instructions already applied at each
public read boundary, with boundary ten denoting the complete invocation. -/
def useBankBoundaryInstructions (s : Fin 11) : ℕ :=
  if h : s.val < 10 then cczUseReadInstructionCount ⟨s.val,h⟩ else nativeUseInstructions.length

private def cvqcPrivate10_useBankHadamardRecipient (g : Fin 4) : UseBankPacket := .inr (.inl (g,1))

private def cvqcPrivate10_useBankControlledUpper (member : Fin 3 → Bool) (g : Fin 3) (r : Fin 2) : UseBankPacket :=
  .inr (.inr (.inl (g,((member g,false,false,r),1))))

/-- Route working labels through the exact original instruction chronology,
using the bank's fixed original resource addresses. -/
def useBankWorkingPrefix (member : Fin 3 → Bool) (s : Fin 11) : Fin 6 → Option UseBankPacket :=
  (nativeUseInstructions.take (useBankBoundaryInstructions s)).foldl
    (CCZNodeAuxPacket.routeUseInstruction cvqcPrivate10_useBankHadamardRecipient (cvqcPrivate10_useBankControlledUpper member)) (some ∘ Sum.inl)

theorem useBankWorkingPrefix_live (member : Fin 3 → Bool) (s : Fin 11) (r : Fin 6)
    (h : r.val < nativeUseWorkingCount s) : (useBankWorkingPrefix member s r).isSome = true := by
  fin_cases s <;> fin_cases r <;> first | rfl | simp [nativeUseWorkingCount] at h

/-- Remove the already consumed trailing addresses from the live chart. -/
def useBankWorkingRole (member : Fin 3 → Bool) (s : Fin 11) (r : Fin (nativeUseWorkingCount s)) : UseBankPacket :=
  let hw : nativeUseWorkingCount s ≤ 6 := by fin_cases s <;> decide
  let j := r.castLE hw
  (useBankWorkingPrefix member s j).get (useBankWorkingPrefix_live member s j r.isLt)

/-- The cleared trailing portion of the original working label table
contains no packet after its direct physical read. -/
theorem useBankWorkingPrefix_deleted (member : Fin 3 → Bool) (s : Fin 11) (r : Fin 6)
    (h : nativeUseWorkingCount s ≤ r.val) : useBankWorkingPrefix member s r = none := by
  fin_cases s <;> fin_cases r <;> first | rfl | simp [nativeUseWorkingCount] at h

theorem useBankWorkingRole_injective (member : Fin 3 → Bool) (s : Fin 11) :
    Function.Injective (useBankWorkingRole member s) := by
  intro r t h
  apply Fin.ext
  fin_cases s
  all_goals
    first | change Fin 6 at r t | change Fin 5 at r t | change Fin 4 at r t | change Fin 3 at r t
    fin_cases r <;> fin_cases t
    all_goals first | rfl | cases h

/-- Exact live physical working roles at every cut of one original use. -/
def CCZTreeNode.useWorkingBank {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (s : Fin 11) : Fin (nativeUseWorkingCount s) ↪ CCZTreePacket depth where
  toFun r := node.useBankPacket member i (useBankWorkingRole (member node i) s r)
  inj' := fun r t h => by
    have hh : (i,useBankWorkingRole (member node i) s r) = (i,useBankWorkingRole (member node i) s t) :=
      node.useBankPacket_injective member h
    exact useBankWorkingRole_injective (member node i) s (congrArg Prod.snd hh)

private def cvqcPrivate10_resolveUseBankPacket (i : Fin 14) : UseBankPacket → CCZResolvedUsePacket
  | .inl r => .inl r
  | .inr (.inl (g,s)) => .inr (CCZNodeAuxPacket.useH i g s)
  | .inr (.inr (.inl (g,e))) => .inr (CCZNodeAuxPacket.gadget i g e)
  | .inr (.inr (.inr (g,s))) => .inr (CCZNodeAuxPacket.lower i g s)

abbrev useBankResolved (i : Fin 14) : UseBankPacket → CCZResolvedUsePacket := cvqcPrivate10_resolveUseBankPacket i

private theorem cvqcPrivate10_resolveUseBankWorkingPrefix (i : Fin 14) (m : Fin 14 → Fin 3 → Bool) (s : Fin 10) (r : Fin 6) :
    (useWorkingAddress i s r).map (resolveUsePacket m) =
      (useBankWorkingPrefix (m i) s.castSucc r).map (cvqcPrivate10_resolveUseBankPacket i) := by
  unfold useWorkingAddress
  change (usePrefixAddress i (cczUseReadInstructionCount s) r).map (resolveUsePacket m) = _
  have h₁ := congrFun (resolveUsePrefixAddress i m (cczUseReadInstructionCount s)) r
  rw [h₁]
  unfold useBankWorkingPrefix useBankBoundaryInstructions
  rw [dif_pos (show s.castSucc.val < 10 from s.isLt)]
  have h₂ := congrFun (CCZNodeAuxPacket.routeUsePrefix_map (cvqcPrivate10_resolveUseBankPacket i)
    cvqcPrivate10_useBankHadamardRecipient (cvqcPrivate10_useBankControlledUpper (m i)) (nativeUseInstructions.take (cczUseReadInstructionCount s))
    (some ∘ Sum.inl)) r
  exact h₂.symm

/-- An active original input role corresponds to the same live working
slot in the common relative bank. -/
theorem useWorkingRole_eq_active (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (r : Fin (nativeUseWorkingCount s.castSucc)) :
    let j := r.castLE (show nativeUseWorkingCount s.castSucc ≤ 6 from by fin_cases s <;> decide)
    resolveUsePacket m (useActiveAddress i s j) = useBankResolved i (useBankWorkingRole (m i) s.castSucc r) := by
  intro j
  let work := useBankWorkingRole (m i) s.castSucc r
  have h : useBankWorkingPrefix (m i) s.castSucc j = some work :=
    (Option.some_get (useBankWorkingPrefix_live (m i) s.castSucc j r.isLt)).symm
  have hEq := cvqcPrivate10_resolveUseBankWorkingPrefix i m s j
  rw [h,Option.map_some] at hEq
  unfold useActiveAddress
  cases hRaw : useWorkingAddress i s j with
  | none => simp only [hRaw,Option.map_none,reduceCtorEq] at hEq
  | some a =>
    simp only [hRaw,Option.map_some,Option.some.injEq] at hEq
    exact hEq

/-- The exact active original working label read by the native compiler
agrees with the typed live bank on every genuine work coordinate. -/
theorem CCZTreeNode.useWorkingBank_eq_active {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (s : Fin 10) (r : Fin (nativeUseWorkingCount s.castSucc)) :
    let j := r.castLE (show nativeUseWorkingCount s.castSucc ≤ 6 from by fin_cases s <;> decide)
    node.useWorkingBank member i s.castSucc r =
      node.resolveUseAddress member i (resolveUsePacket (member node) (useActiveAddress i s j)) := by
  intro j
  let m := member node
  let work := useBankWorkingRole (m i) s.castSucc r
  have hAt : resolveUsePacket m (useActiveAddress i s j) = cvqcPrivate10_resolveUseBankPacket i work := useWorkingRole_eq_active m i s r
  change node.useBankPacket member i work = node.resolveUseAddress member i (resolveUsePacket m (useActiveAddress i s j))
  rw [hAt]
  rcases work with r | (⟨g,t⟩ | (⟨g,e⟩ | ⟨g,t⟩)) <;> rfl

/-- Once the invocation is complete, its three live packets are exactly
the ones exposed to the next syndrome stage. -/
theorem CCZTreeNode.useWorkingBank_terminal {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 3) :
    node.useWorkingBank member i 10 r = .inr (node,CCZNodeAuxPacket.useOutput (member node i) i r) := by
  fin_cases r <;> rfl

/-- The data endpoints of a controlled call are the two working roles in
its original live register, in gate control/target order. -/
def nativeUseControlledWorkingSite (g : Fin 3) : Fin 2 ↪ Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc) :=
  (nativeControlledSelect g).trans (finCongr (by fin_cases g <;> rfl)).toEmbedding

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)

/-- Exact placed live working packet basis at an original group boundary. -/
noncomputable def useWorkingPlace (s : Fin 11) : Fin (nativeUseWorkingCount s) × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.useWorkingBank member i s) P.place

/-- The two data inputs to every controlled Bell command are exactly the
specified current working packets, including earlier teleportations. -/
theorem useReadPlace_controlled_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (g : Fin 3) (r : Fin 2) (j : Fin (3*7^v)) :
    P.useReadPlace node member split tracks i (cczUseControlCut g)
      (cczUseControlledRoleIndex g (controlledInputSites split tracks r),j) =
      P.useWorkingPlace node member i (cczUseControlCut g).castSucc (nativeUseControlledWorkingSite g r,j) := by
  change P.place (node.resolveUseAddress member i (resolveUsePacket (member node)
    (cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g (controlledInputSites split tracks r)))),j) =
    P.place (node.useWorkingBank member i (cczUseControlCut g).castSucc (nativeUseControlledWorkingSite g r),j)
  rw [cczUseReadRole_controlled,controlledEndpointEquiv_data,node.useWorkingBank_eq_active]
  rfl

def controlledUseResourceAddress (g : Fin 3) : GadgetMemberEndpoint 2 ⊕ Fin 2 → CCZNodeAuxPacket
  | .inl a => CCZNodeAuxPacket.gadget i g ((member node i g,a.1),a.2)
  | .inr r => CCZNodeAuxPacket.lower i g r

/-- All remaining measured Bell inputs use the exact selected original
member endpoints and independently initialized lower packets. -/
theorem useReadPlace_controlled_resource (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (g : Fin 3) (p : Fin 8 × Bool) (e : GadgetMemberEndpoint 2 ⊕ Fin 2)
    (h : controlledEndpointEquiv split tracks (.inl p) = .inr e) (j : Fin (3*7^v)) :
    P.useReadPlace node member split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p,j) =
      P.place (.inr (node,controlledUseResourceAddress node member i g e),j) := by
  change P.place (node.resolveUseAddress member i (resolveUsePacket (member node)
    (cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p))),j) = _
  rw [cczUseReadRole_controlled,h]
  cases e with
  | inl a =>
    change P.place (.inr (node,if member node i g then _ else _),j) = _
    unfold controlledUseResourceAddress
    cases member node i g <;> rfl
  | inr r =>
    change P.place (.inr (node,if member node 0 0 then _ else _),j) = _
    split <;> rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestControlledUse


set_option autoImplicit false
set_option maxRecDepth 5300
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose Distillation

private theorem cvqcPrivate11_cczControlRoleCount (g : Fin 3) : 16 = cczUseReadRoleCount (cczUseControlCut g) := by
  fin_cases g <;> rfl

private def cvqcPrivate11_cczControlBellIndex : Fin 8 × Bool ≃ Fin 16 :=
  ((Equiv.refl (Fin 8)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- The pre/post controlled register counts coincide. -/
def nativeUseControlledNext (g : Fin 3) : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc) ≃
    Fin (nativeUseWorkingCount (cczUseControlCut g).succ) :=
  finCongr (by fin_cases g <;> rfl)

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)

/-- The current call's fresh auxiliary packets are all outside its starting
working register. Earlier resources may already have supplied working packets. -/
theorem useWorkingBank_ne_controlResource (g : Fin 3) (j : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc))
    (e : GadgetMemberEndpoint 2 ⊕ Fin 2) :
    node.useWorkingBank member i (cczUseControlCut g).castSucc j ≠ .inr (node,CCZGlobalPreparationLayout.controlledUseResourceAddress node member i g e) := by
  intro h
  cases e with
  | inl a =>
    have hh : (i,useBankWorkingRole (member node i) (cczUseControlCut g).castSucc j) =
        ((i,Sum.inr (Sum.inr (Sum.inl (g,((member node i g,a.1),a.2))))) : Fin 14 × UseBankPacket) :=
      node.useBankPacket_injective member h
    have he := congrArg Prod.snd hh
    fin_cases g
    · change Fin 5 at j
      fin_cases j <;> cases he
    · change Fin 4 at j
      fin_cases j <;> cases he
    · change Fin 3 at j
      fin_cases j <;> cases he
  | inr r =>
    have hh : (i,useBankWorkingRole (member node i) (cczUseControlCut g).castSucc j) =
        ((i,Sum.inr (Sum.inr (Sum.inr (g,r)))) : Fin 14 × UseBankPacket) :=
      node.useBankPacket_injective member h
    have he := congrArg Prod.snd hh
    fin_cases g
    · change Fin 5 at j
      fin_cases j <;> cases he
    · change Fin 4 at j
      fin_cases j <;> cases he
    · change Fin 3 at j
      fin_cases j <;> cases he

/-- The chosen controlled call replaces its two working rows by the two
actual upper output endpoints and keeps every other working address. -/
theorem useWorkingBank_controlled_next (g : Fin 3) (j : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc)) :
    node.useWorkingBank member i (cczUseControlCut g).succ (nativeUseControlledNext g j) =
      if j = nativeUseControlledWorkingSite g 0 then .inr (node,CCZNodeAuxPacket.upper i g (member node i g) 0)
      else if j = nativeUseControlledWorkingSite g 1 then .inr (node,CCZNodeAuxPacket.upper i g (member node i g) 1)
      else node.useWorkingBank member i (cczUseControlCut g).castSucc j := by
  fin_cases g
  · change Fin 5 at j
    fin_cases j <;> rfl
  · change Fin 4 at j
    fin_cases j <;> rfl
  · change Fin 3 at j
    fin_cases j <;> rfl

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3)

noncomputable def useControlledBellPlace : Fin 16 × Fin (3*7^v) ↪ Fin ambient :=
  (((finCongr (cvqcPrivate11_cczControlRoleCount g)).toEmbedding).prodMap (Function.Embedding.refl _)).trans
    (P.useReadPlace node member split tracks i (cczUseControlCut g))

theorem useEval_controlled_eq :
    packetCliffordEval (cczUseReadGateWord (cczUseControlCut g)) (cczUseReadWord (cczUseControlCut g))
      (P.useReadPlace node member split tracks i (cczUseControlCut g)) =
      nativeBellReadEval (pairs := 8) (P.useControlledBellPlace node member split tracks i g) := by
  fin_cases g <;> rfl

private theorem cvqcPrivate11_useControlledBellPlace_index (p : Fin 8 × Bool) (j : Fin (3*7^v)) :
    P.useControlledBellPlace node member split tracks i g (cvqcPrivate11_cczControlBellIndex p,j) =
      P.useReadPlace node member split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p,j) := rfl

/-- The actual four output packets of the selected original controlled member. -/
def useControlledOutputPacket (s : Fin 4) : CCZTreePacket depth :=
  .inr (node,controlledUseResourceAddress node member i g (.inl ((false,tracks s),1)))

private theorem cvqcPrivate11_output_outside_bell (s : Fin 4) (j : Fin (3*7^v)) :
    P.place (useControlledOutputPacket node member tracks i g s,j) ∉ Set.range
      (P.useControlledBellPlace node member split tracks i g) := by
  rintro ⟨⟨r,k⟩,h⟩
  obtain ⟨p,rfl⟩ := cvqcPrivate11_cczControlBellIndex.surjective r
  rw [P.cvqcPrivate11_useControlledBellPlace_index node member split tracks i g p k] at h
  rcases hp : controlledEndpointEquiv split tracks (.inl p) with d | e
  · have hd : p = controlledInputSites split tracks d := by
      apply Sum.inl.inj
      apply (controlledEndpointEquiv split tracks).injective
      rw [hp,controlledEndpointEquiv_data]
    subst p
    rw [P.useReadPlace_controlled_data node member i split tracks g d k] at h
    exact node.useWorkingBank_ne_controlResource member i g _ (.inl ((false,tracks s),1))
      (congrArg Prod.fst (P.place.injective h))
  · rw [P.useReadPlace_controlled_resource node member i split tracks g p e hp k] at h
    have he := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst (P.place.injective h)))
    change controlledUseResourceAddress node member i g e =
      controlledUseResourceAddress node member i g (.inl ((false,tracks s),1)) at he
    have hIn : e = .inl ((false,tracks s),1) := by
      rcases e with a | l
      · change CCZNodeAuxPacket.gadget i g ((member node i g,a.1),a.2) =
          CCZNodeAuxPacket.gadget i g ((member node i g,(false,tracks s)),1) at he
        have hh := congrArg (fun p : Fin 14 × Fin 3 × GadgetEndpoint 2 => p.2.2)
          (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he)))))
        exact congrArg Sum.inl (Prod.ext (congrArg (fun p : GadgetEndpoint 2 => p.1.2) hh)
          (congrArg (fun p : GadgetEndpoint 2 => p.2) hh))
      · cases he
    have hEnds : (Sum.inl p : NativeControlledEndpoint) = .inr s := by
      apply (controlledEndpointEquiv split tracks).injective
      rw [hp,controlledEndpointEquiv_output,hIn]
    cases hEnds

private theorem cvqcPrivate11_working_off_control_bell
    (r : NativeControlledUnselected (nativeUseControlledWorkingSite g)) (j : Fin (3*7^v)) :
    P.useWorkingPlace node member i (cczUseControlCut g).castSucc (r.1,j) ∉ Set.range
      (P.useControlledBellPlace node member split tracks i g) := by
  rintro ⟨⟨w,k⟩,h⟩
  obtain ⟨p,rfl⟩ := cvqcPrivate11_cczControlBellIndex.surjective w
  rw [P.cvqcPrivate11_useControlledBellPlace_index node member split tracks i g p k] at h
  rcases hp : controlledEndpointEquiv split tracks (.inl p) with d | e
  · have hd : p = controlledInputSites split tracks d := by
      apply Sum.inl.inj
      apply (controlledEndpointEquiv split tracks).injective
      rw [hp,controlledEndpointEquiv_data]
    subst p
    rw [P.useReadPlace_controlled_data node member i split tracks g d k] at h
    have he := congrArg Prod.fst ((P.useWorkingPlace node member i (cczUseControlCut g).castSucc).injective h)
    exact r.2 ⟨d,he⟩
  · rw [P.useReadPlace_controlled_resource node member i split tracks g p e hp k] at h
    exact node.useWorkingBank_ne_controlResource member i g r.1 e (congrArg Prod.fst (P.place.injective h.symm))

/-- Exact physically retained reference of the actual eight Bell reads. The
four selected resource outputs and all unmeasured working rows are read
without changing or tracing their basis coordinates. -/
noncomputable def useControlledSpectators {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (r : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g)) :
    NativeControlledReference v (nativeUseControlledWorkingSite g) Ref :=
  (fun s p => packetBit (r ⟨P.place (useControlledOutputPacket node member tracks i g s,finProdFinEquiv p),
      P.cvqcPrivate11_output_outside_bell node member split tracks i g s _⟩),
    fun j p => packetBit (r ⟨P.useWorkingPlace node member i (cczUseControlCut g).castSucc (j.1,finProdFinEquiv p),
      P.cvqcPrivate11_working_off_control_bell node member split tracks i g j _⟩),memory r)

/-- The actual pre-Bell coordinates are the two selected inputs followed
by the matching member's measured fresh resources. -/
noncomputable def useControlledBellPackets (x : Qubits ambient) : Fin 8 × Bool → Report v :=
  let w := bellPacketBasis v 8 (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).1
  packetData (fun j => (w j).1) (fun j => (w j).2)

theorem useControlledBellPackets_at (x : Qubits ambient) (r : Fin 8 × Bool) (p : Positions v) :
    P.useControlledBellPackets node member split tracks i g x r p =
      packetBit (x (P.useReadPlace node member split tracks i (cczUseControlCut g)
        (cczUseControlledRoleIndex g r,finProdFinEquiv p))) := by
  have hPair : P.useControlledBellPackets node member split tracks i g x r p =
      packetBit (x (P.useControlledBellPlace node member split tracks i g (cvqcPrivate11_cczControlBellIndex r,finProdFinEquiv p))) := by
    rcases r with ⟨j,b⟩
    cases b <;> rfl
  exact hPair.trans (congrArg (fun a : Fin ambient => packetBit (x a))
    (P.cvqcPrivate11_useControlledBellPlace_index node member split tracks i g r (finProdFinEquiv p)))

/-- Reassemble the two measured working inputs and all untouched working
inputs in the exact original order before the selected controlled group. -/
theorem useControlledInputBasis_eq {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (x : Qubits ambient) :
    let z := P.useControlledSpectators node member split tracks i g memory
      (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2
    let site := nativeUseControlledWorkingSite g
    (selectedRegister site (Report v)).symm
      (P.useControlledBellPackets node member split tracks i g x ∘ controlledInputSites split tracks,z.2.1) =
      (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).castSucc) x).1 := by
  intro z site
  funext j p
  by_cases h : j ∈ Set.range site
  · obtain ⟨r,rfl⟩ := h
    rw [selectedRegister_symm_used,Function.comp_apply,P.useControlledBellPackets_at node member split tracks i g,
      P.useReadPlace_controlled_data node member i split tracks g r (finProdFinEquiv p),ambientPacketBasis_used]
  · change (selectedRegister site (Report v)).symm
      (P.useControlledBellPackets node member split tracks i g x ∘ controlledInputSites split tracks,z.2.1)
        (⟨j,h⟩ : NativeControlledUnselected site).1 p = _
    rw [selectedRegister_symm_unused,ambientPacketBasis_used]
    rfl

/-- A separated honest controlled resource is the literal input of the
physical eight-pair factor theorem, on the same entangled working basis. -/
theorem useControlledInput_product {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v)) (out : Fin 4 → Pad (Positions v))
    (φ : RegisterBasis v (nativeUseWorkingCount (cczUseControlCut g).castSucc) → Ref → ℂ) (x : Qubits ambient) :
    let bell := P.useControlledBellPlace node member split tracks i g
    let z := P.useControlledSpectators node member split tracks i g memory (ambientPacketBasis bell x).2
    ambientHonestControlledState bell (nativeUseControlledWorkingSite g)
      (P.useControlledSpectators node member split tracks i g memory) split tracks π left right out (member node i g) φ x =
        φ (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).castSucc) x).1 z.2.2 *
          controlledResourceCipher split tracks π left right out (member node i g)
            (fun j => P.useControlledBellPackets node member split tracks i g x j.1) z.1 := by
  intro bell z
  have h := P.useControlledInputBasis_eq node member split tracks i g memory x
  dsimp only at h
  unfold ambientHonestControlledState ambientPacketState
  dsimp only
  change φ ((selectedRegister (nativeUseControlledWorkingSite g) (Report v)).symm
      (P.useControlledBellPackets node member split tracks i g x ∘ controlledInputSites split tracks,z.2.1)) z.2.2 * _ = _
  rw [h]
  rfl

/-- The controlled working output is the original live register chart for
the next command, with the physical upper endpoints in their actual rows. -/
theorem useControlledWorkingBasis_eq {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (x : Qubits ambient) :
    nativeControlledWorkingBasis (nativeUseControlledWorkingSite g) tracks
      (P.useControlledSpectators node member split tracks i g memory
        (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2) =
      (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).succ) x).1 ∘ nativeUseControlledNext g := by
  let site := nativeUseControlledWorkingSite g
  let z := P.useControlledSpectators node member split tracks i g memory
    (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2
  have hSelected (j : Fin 2) (p : Positions v) :
      nativeControlledWorkingBasis site tracks z (site j) p =
      (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).succ) x).1
        (nativeUseControlledNext g (site j)) p := by
    have hUpper : node.useWorkingBank member i (cczUseControlCut g).succ
        (nativeUseControlledNext g (site j)) = .inr (node,CCZNodeAuxPacket.upper i g (member node i g) j) := by
      have hNe : site 1 ≠ site 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (site.injective h)
      fin_cases j
      · change node.useWorkingBank member i (cczUseControlCut g).succ (nativeUseControlledNext g (site 0)) = _
        rw [node.useWorkingBank_controlled_next member i g,if_pos (show site 0 = nativeUseControlledWorkingSite g 0 from rfl)]
        rfl
      · change node.useWorkingBank member i (cczUseControlCut g).succ (nativeUseControlledNext g (site 1)) = _
        rw [node.useWorkingBank_controlled_next member i g,if_neg hNe,
          if_pos (show site 1 = nativeUseControlledWorkingSite g 1 from rfl)]
        rfl
    have hPacket : node.useWorkingBank member i (cczUseControlCut g).succ (nativeUseControlledNext g (site j)) =
        useControlledOutputPacket node member tracks i g (tracks.symm (false,j)) := by
      rw [hUpper]
      unfold useControlledOutputPacket
      rw [tracks.apply_symm_apply]
      rfl
    unfold nativeControlledWorkingBasis
    rw [selectedRegister_symm_used,ambientPacketBasis_used]
    change packetBit (x (P.place (useControlledOutputPacket node member tracks i g (tracks.symm (false,j)),finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (cczUseControlCut g).succ
        (nativeUseControlledNext g (site j)),finProdFinEquiv p)))
    rw [hPacket]

  funext j p
  change nativeControlledWorkingBasis site tracks z j p = _
  by_cases hj : j ∈ Set.range site
  · obtain ⟨r,rfl⟩ := hj
    exact hSelected r p
  · have h0 : j ≠ site 0 := fun h => hj ⟨0,h.symm⟩
    have h1 : j ≠ site 1 := fun h => hj ⟨1,h.symm⟩
    have hPacket := node.useWorkingBank_controlled_next member i g j
    rw [if_neg h0,if_neg h1] at hPacket
    change nativeControlledWorkingBasis site tracks z (⟨j,hj⟩ : NativeControlledUnselected site).1 p = _
    unfold nativeControlledWorkingBasis
    rw [selectedRegister_symm_unused,Function.comp_apply,ambientPacketBasis_used]
    change packetBit (x (P.place (node.useWorkingBank member i (cczUseControlCut g).castSucc j,finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (cczUseControlCut g).succ
        (nativeUseControlledNext g j),finProdFinEquiv p)))
    rw [hPacket]

/-- The original four upper/lower output packets and the retained working
register appear with the exact fixed-key controlled branch coefficient. -/
theorem useControlledCommand_honestFactor {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (keys : RegisterKeys v (nativeUseWorkingCount (cczUseControlCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (cczUseControlCut g).castSucc) → Ref → ℂ)
    (hKeys : packetData left right ∘ controlledInputSites split tracks = keys ∘ nativeUseControlledWorkingSite g)
    (x : Qubits ambient) :
    let place := P.useControlledBellPlace node member split tracks i g
    let site := nativeUseControlledWorkingSite g
    let chart := P.useControlledSpectators node member split tracks i g memory
    let E := packetCliffordEval (cczUseReadGateWord (cczUseControlCut g)) (cczUseReadWord (cczUseControlCut g))
      (P.useReadPlace node member split tracks i (cczUseControlCut g))
    let raw := nativeBellRawPair (v := v) (pairs := 8) (HonestSourceEval.evalReport E (16*(3*7^v)) x)
    let z := chart (ambientPacketBasis place x).2
    let a := (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).succ) x).1 ∘ nativeUseControlledNext g
    let down := fun j => z.1 (tracks.symm (true,j))
    let c := member node i g
    runLayered E.circ
      (ambientHonestControlledState place site chart split tracks π left right out c (encodeRegister v _ π keys ψ)) x =
      match decodeBellPairs v 8 π left right raw with
      | none => 0
      | some label => controlledCNOTRawScalar split tracks π left right out c raw label down *
          encodeRegister v _ π (controlledRegisterKeys site split tracks π keys out c label)
            (if c then logicalCNOTAt site ψ else ψ) a z.2.2 := by
  intro place site chart E raw z a down c
  let F := nativeBellReadEval (pairs := 8) place
  have he : E = F := P.useEval_controlled_eq node member split tracks i g
  have hCommand : (E.circ : Layered ambient) = (F.circ : Layered ambient) := by
    exact congrArg Prod.fst (EvalCircuit.restrictWires_congr (ambient := ambient) (show E.N = ambient from rfl)
      (show F.N = ambient from rfl) he)
  have hRaw : raw = bellPacketBasis v 8 (ambientPacketBasis place x).1 := by
    have hReports : HonestSourceEval.evalReport E (16*(3*7^v)) x = HonestSourceEval.evalReport F (16*(3*7^v)) x := by
      exact EvalCircuit.evalReport_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl) he _ x
    have hPaired : raw = nativeBellRawPair (v := v) (pairs := 8) (HonestSourceEval.evalReport F (16*(3*7^v)) x) :=
      congrArg (nativeBellRawPair (v := v) (pairs := 8)) hReports
    exact hPaired.trans (nativeBellReadEval_rawPairs (v := v) (pairs := 8) (ambient := ambient) place x)
  have hA : a = nativeControlledWorkingBasis site tracks z :=
    (P.useControlledWorkingBasis_eq node member split tracks i g memory x).symm
  let input : QState ambient :=
    ambientHonestControlledState place site chart split tracks π left right out c (encodeRegister v _ π keys ψ)
  let result (word : Fin 8 → BellRecord v) (working : RegisterBasis v (nativeUseWorkingCount (cczUseControlCut g).castSucc)) :=
    match decodeBellPairs v 8 π left right word with
    | none => 0
    | some label => controlledCNOTRawScalar split tracks π left right out c word label down *
        encodeRegister v _ π (controlledRegisterKeys site split tracks π keys out c label)
          (if c then logicalCNOTAt site ψ else ψ) working z.2.2
  change @runLayered ambient E.circ input x = result raw a
  calc
    _ = @runLayered ambient F.circ input x := congrArg (fun C : Layered ambient => @runLayered ambient C input x) hCommand
    _ = result (bellPacketBasis v 8 (ambientPacketBasis place x).1) (nativeControlledWorkingBasis site tracks z) :=
      nativeBellReadEval_honestControlledFactor (v := v) (ambient := ambient) place site chart split tracks π left right out c keys ψ hKeys x
    _ = _ := congrArg₂ result hRaw.symm hA.symm

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestFirstUse


set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)

noncomputable def originalUseHadamardPairPlace (g : Fin 4) : Fin 2 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets ⟨fun s => .inr (node,CCZNodeAuxPacket.useH i g s),fun a b h => by
    have hh : ((i,Sum.inr (Sum.inl (g,a))) : Fin 14 × UseBankPacket) = (i,Sum.inr (Sum.inl (g,b))) :=
      node.useBankPacket_injective member h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd hh)))⟩ P.place

private theorem cvqcPrivate12_originalUseHadamardPair_disjoint (g : Fin 4) :
    Disjoint (Set.range (P.useInput node member i)) (Set.range (P.originalUseHadamardPairPlace node member i g)) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨a,j⟩,hA⟩ ⟨⟨b,k⟩,hB⟩
  have hh : ((i,Sum.inl a) : Fin 14 × UseBankPacket) = (i,Sum.inr (Sum.inl (g,b))) :=
    node.useBankPacket_injective member (congrArg Prod.fst (P.place.injective (hA.trans hB.symm)))
  exact Sum.inl_ne_inr (congrArg Prod.snd hh)

/-- The first native H is addressed to working packet 5, with its two
original resource endpoints. -/
noncomputable def firstUseHPlacement : NativeHadamardPlacement v 6 ambient :=
  ⟨P.useInput node member i,P.originalUseHadamardPairPlace node member i 0,5,P.cvqcPrivate12_originalUseHadamardPair_disjoint node member i 0⟩

/-- The six physical packets after the first H consist of the untouched five
incoming packets and the original fresh recipient at position 5. -/
theorem firstUseH_outputReport (x : Qubits ambient) :
    (P.firstUseHPlacement node member i).outputReport x =
      (ambientPacketBasis (CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place) x).1 := by
  funext r p
  let H := P.firstUseHPlacement node member i
  change Function.update (ambientPacketBasis H.working x).1 5 ((ambientPacketBasis H.resource x).1 1) r p = _
  rw [ambientPacketBasis_used]
  by_cases h : r = 5
  · subst r
    rw [Function.update_self,ambientPacketBasis_used]
    change packetBit (x (P.place (.inr (node,CCZNodeAuxPacket.useH i 0 1),finProdFinEquiv p))) =
      packetBit (x (P.place (node.useAfterFirstH member i 5,finProdFinEquiv p)))
    rw [node.useAfterFirstH_at]
  · rw [Function.update_of_ne h,ambientPacketBasis_used]
    change packetBit (x (P.place (node.useInputPacket member i r,finProdFinEquiv p))) =
      packetBit (x (P.place (node.useAfterFirstH member i r,finProdFinEquiv p)))
    rw [node.useAfterFirstH_away member i h]

private theorem cvqcPrivate12_firstUseH_bell_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    let q := P.useReadPlace node member split tracks i 0
    (cczUseReadSplit 0).selected q = (P.firstUseHPlacement node member i).bell := by
  intro q
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  fin_cases r
  · rfl
  · change P.place (node.resolveUseAddress member i (resolveUsePacket (member node) (useHadamard i 0 0)),j) = _
    change P.place (Sum.inr (node,(if member node 0 0 then _ else _)),j) = _
    split <;> rfl

theorem firstUseH_bell_placement (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    (cczUseReadSplit 0).selected (P.useReadPlace node member split tracks i 0) = (P.firstUseHPlacement node member i).bell :=
  P.cvqcPrivate12_firstUseH_bell_eq node member i split tracks

/-- Representative of an unchanged reference outside the six initial
working packets of this invocation. -/
noncomputable def initialUseFiberBase (u : AmbientPacketReference (P.useInput node member i)) : Qubits ambient :=
  (ambientPacketBasis (P.useInput node member i)).symm (0,u)

private theorem cvqcPrivate12_useHadamardPairReport_initialFiber (g : Fin 4) (x : Qubits ambient) :
    (ambientPacketBasis (P.originalUseHadamardPairPlace node member i g)
      (P.initialUseFiberBase node member i (ambientPacketBasis (P.useInput node member i) x).2)).1 =
    (ambientPacketBasis (P.originalUseHadamardPairPlace node member i g) x).1 := by
  let q := P.useInput node member i
  let h := P.originalUseHadamardPairPlace node member i g
  let z := P.initialUseFiberBase node member i (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  funext a p
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  let w := h (a,finProdFinEquiv p)
  have hw : w ∉ Set.range q := fun hq =>
    (Set.disjoint_left.mp (P.cvqcPrivate12_originalUseHadamardPair_disjoint node member i g)) hq ⟨_,rfl⟩
  have hZ := ambientPacketBasis_unused q z ⟨w,hw⟩
  rw [hz] at hZ
  exact congrArg packetBit hZ.symm

/-- The exact two initial working-register pullbacks before the first H. -/
noncomputable def firstUsePreludeCipher {Ref : Type*} (φ : RegisterBasis v 6 → Ref → ℂ) : RegisterBasis v 6 → Ref → ℂ :=
  fun a r => φ (nativeCNOTAtEquiv (useAddressPair 0 3 (by decide)) (nativeCNOTAtEquiv (useAddressPair 1 4 (by decide)) a)) r

/-- The original first group performs both transversal prelude CNOTs and
then the first authenticated H consumption on the original working bank. -/
theorem firstUseCommand_honestPhysical {Ref : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (φ : RegisterBasis v 6 → Ref → ℂ) (x : Qubits ambient)
    (hWorking : ∀ y, memory (P.initialUseFiberBase node member i (ambientPacketBasis (P.useInput node member i) y).2) = memory y)
    (hBell : ∀ y, memory ((P.firstUseHPlacement node member i).untouchedBase
      (ambientPacketBasis (P.firstUseHPlacement node member i).bell y).2) = memory y) :
    let H := P.firstUseHPlacement node member i
    let raw := let b := ambientPacketBasis H.bell x; (b.1 0,b.1 1)
    let ψ : QState ambient := fun y =>
      φ (ambientPacketBasis H.working y).1 (memory y) * encryptedHadamardResource v π first second
        ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    runLayered (packetCliffordEval (cczUseReadGateWord 0) (cczUseReadWord 0) (P.useReadPlace node member split tracks i 0)).circ ψ x =
      physicalHadamardAt v 6 π 5 first second raw (firstUsePreludeCipher φ) (H.outputReport x) (memory x) := by
  intro H raw ψ
  let q := P.useReadPlace node member split tracks i 0
  let before : Layered ambient := (cczUseReadSplit 0).beforeCircuit q
  let after : Layered ambient := (nativeBellReadEval (pairs := 1) H.bell).circ
  have hSplit := cczUseEval_run_before_after 0 q ψ
  have hAfter : (EvalCircuit.restrictWires ((cczUseReadSplit 0).finalEval q)
      ((cczUseReadSplit 0).read.eval_wires ((cczUseReadSplit 0).selected q))).1 = after := by
    have he : (cczUseReadSplit 0).finalEval q = nativeBellReadEval (pairs := 1) H.bell := by
      change nativeBellReadEval (pairs := 1) ((cczUseReadSplit 0).selected q) = _
      rw [P.cvqcPrivate12_firstUseH_bell_eq node member i split tracks]
    exact congrArg Prod.fst (EvalCircuit.restrictWires_congr _ (show (nativeBellReadEval (pairs := 1) H.bell).N = ambient from rfl) he)
  dsimp only at hSplit
  rw [hAfter] at hSplit
  rw [hSplit]
  let input := P.useInput node member i
  let κ (r : AmbientPacketReference input) := P.initialUseFiberBase node member i r
  let G (f : RegisterBasis v 6 → Ref → ℂ) (a : RegisterBasis v 6) (r : AmbientPacketReference input) :=
    f a (memory (κ r)) * encryptedHadamardResource v π first second
      ((ambientPacketBasis H.resource (κ r)).1 0) ((ambientPacketBasis H.resource (κ r)).1 1)
  have hG (f : RegisterBasis v 6 → Ref → ℂ) : ambientPacketState input (G f) = fun y =>
      f (ambientPacketBasis H.working y).1 (memory y) * encryptedHadamardResource v π first second
        ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1) := by
    funext y
    change f (ambientPacketBasis H.working y).1 (memory (κ (ambientPacketBasis input y).2)) *
      encryptedHadamardResource v π first second ((ambientPacketBasis H.resource (κ (ambientPacketBasis input y).2)).1 0)
        ((ambientPacketBasis H.resource (κ (ambientPacketBasis input y).2)).1 1) = _
    have hm := hWorking y
    have hr := P.cvqcPrivate12_useHadamardPairReport_initialFiber node member i 0 y
    change memory (κ (ambientPacketBasis input y).2) = memory y at hm
    change (ambientPacketBasis H.resource (κ (ambientPacketBasis input y).2)).1 = (ambientPacketBasis H.resource y).1 at hr
    rw [hm,hr]
  have hψ : ψ = ambientPacketState input (G φ) := (hG φ).symm
  have hPre : runLayered before (ambientPacketState input (G φ)) = ambientPacketState input (G (firstUsePreludeCipher φ)) :=
    P.firstUsePrelude_run node member split tracks i (G φ)
  change runLayered after (runLayered before ψ) x = _
  rw [hψ,hPre,hG]
  exact H.run_honestPhysical memory π first second (firstUsePreludeCipher φ) hBell x

/-- The literal first group gives the chronological encoded prelude and
first H, with the exact strict Bell result and updated pad table. -/
theorem firstUseCommand_honestFactor {Ref : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v 6) (ψ : Qubits 6 → Ref → ℂ) (x : Qubits ambient)
    (hWorking : ∀ y, memory (P.initialUseFiberBase node member i (ambientPacketBasis (P.useInput node member i) y).2) = memory y)
    (hBell : ∀ y, memory ((P.firstUseHPlacement node member i).untouchedBase
      (ambientPacketBasis (P.firstUseHPlacement node member i).bell y).2) = memory y) :
    let H := P.firstUseHPlacement node member i
    let raw := let b := ambientPacketBasis H.bell x; (b.1 0,b.1 1)
    let g₀ := useAddressPair (0 : Fin 6) 3 (by decide)
    let g₁ := useAddressPair (1 : Fin 6) 4 (by decide)
    let k := registerCNOTKeys g₁ (registerCNOTKeys g₀ keys)
    let state := logicalCNOTAt g₁ (logicalCNOTAt g₀ ψ)
    let input : QState ambient := fun y =>
      encodeRegister v 6 π keys ψ (ambientPacketBasis H.working y).1 (memory y) * encryptedHadamardResource v π first second
        ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    let output := (ambientPacketBasis (CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place) x).1
    runLayered (packetCliffordEval (cczUseReadGateWord 0) (cczUseReadWord 0) (P.useReadPlace node member split tracks i 0)).circ input x =
      match decodeBell v π (k 5) first raw with
      | none => 0
      | some b => authenticatedHadamardCoeff v π (k 5) first second raw b *
          encodeRegister v 6 π (Function.update k 5 (absorbLogicalFrame π second b.1 b.2))
            (logicalHadamardAt 5 state) output (memory x) := by
  intro H raw g₀ g₁ k state input output
  have hp : firstUsePreludeCipher (encodeRegister v 6 π keys ψ) = encodeRegister v 6 π k state := by
    have h₀ : physicalCNOTAt g₀ (encodeRegister v 6 π keys ψ) =
        encodeRegister v 6 π (registerCNOTKeys g₀ keys) (logicalCNOTAt g₀ ψ) := by
      funext a r
      exact physicalCNOTAt_factor g₀ π keys ψ a r
    change physicalCNOTAt g₁ (physicalCNOTAt g₀ (encodeRegister v 6 π keys ψ)) = _
    rw [h₀]
    funext a r
    exact physicalCNOTAt_factor g₁ π (registerCNOTKeys g₀ keys) (logicalCNOTAt g₀ ψ) a r
  refine (P.firstUseCommand_honestPhysical node member i split tracks memory π first second
    (encodeRegister v 6 π keys ψ) x hWorking hBell).trans ?_
  rw [hp,P.firstUseH_outputReport node member i x]
  exact physicalHadamardAt_factor v 6 π k 5 first second raw state output (memory x)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedUseRawRecord


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose
open scoped BigOperators Classical

private def cvqcPrivate13_nativeUseDirectCut (j : Fin 3) : Fin 10 := ![1,5,7] j

private def cvqcPrivate13_hadamardUseReportIndex (g : Fin 4) : Fin 2 ≃ Fin (cczUseReadWord (cczUseOpenHadamard g)).length :=
  finCongr (by fin_cases g <;> rfl)

private def cvqcPrivate13_controlledUseReportIndex (g : Fin 3) : Fin 8 × Bool ≃ Fin (cczUseReadWord (cczUseControlCut g)).length :=
  (((Equiv.refl (Fin 8)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (by fin_cases g <;> rfl))

abbrev nativeControlledUseReportIndex (g : Fin 3) := cvqcPrivate13_controlledUseReportIndex g

private def cvqcPrivate13_directUseReportIndex (j : Fin 3) : Fin (cczUseReadWord (cvqcPrivate13_nativeUseDirectCut j)).length :=
  ⟨0,by fin_cases j <;> decide⟩

/-- Read each original grouped raw packet word in the fixed native verifier
record order, without changing any of its actual physical coordinates. -/
def useBankRawRecord {v : ℕ} (raw : CCZGlobalPreparationLayout.UseBankReports v) : UseRawRecord v :=
  (fun g => (raw (cczUseOpenHadamard g) (cvqcPrivate13_hadamardUseReportIndex g 0),
    raw (cczUseOpenHadamard g) (cvqcPrivate13_hadamardUseReportIndex g 1)),
   fun g p => (raw (cczUseControlCut g) (cvqcPrivate13_controlledUseReportIndex g (p,false)),
     raw (cczUseControlCut g) (cvqcPrivate13_controlledUseReportIndex g (p,true))),
   fun j => raw (cvqcPrivate13_nativeUseDirectCut j) (cvqcPrivate13_directUseReportIndex j))

private def cvqcPrivate13_rawRecordUseBankReports {v : ℕ} (raw : UseRawRecord v) : CCZGlobalPreparationLayout.UseBankReports v := by
  let H (g : Fin 4) (r : Fin 2) := ![(raw.1 g).1,(raw.1 g).2] r
  let G (g : Fin 3) (r : Fin (cczUseReadWord (cczUseControlCut g)).length) :=
    let p := (cvqcPrivate13_controlledUseReportIndex g).symm r
    if p.2 then (raw.2.1 g p.1).2 else (raw.2.1 g p.1).1
  intro s
  refine Fin.cases (H 0) (fun t => ?_) s
  refine Fin.cases (fun _ => raw.2.2 0) (fun t => ?_) t
  refine Fin.cases (H 1) (fun t => ?_) t
  refine Fin.cases (G 0) (fun t => ?_) t
  refine Fin.cases (H 2) (fun t => ?_) t
  refine Fin.cases (fun _ => raw.2.2 1) (fun t => ?_) t
  refine Fin.cases (G 1) (fun t => ?_) t
  refine Fin.cases (fun _ => raw.2.2 2) (fun t => ?_) t
  refine Fin.cases (G 2) (fun t => ?_) t
  exact Fin.cases (H 3) (fun t => t.elim0) t

/-- Each native packet report appears once in the regrouped strict raw
record, including the interleaved X and Z words of all eight Bell pairs. -/
def useBankRawRecordEquiv (v : ℕ) : CCZGlobalPreparationLayout.UseBankReports v ≃ UseRawRecord v where
  toFun := useBankRawRecord
  invFun := cvqcPrivate13_rawRecordUseBankReports
  left_inv raw := by
    funext s j
    fin_cases s
    all_goals
      first | change Fin 1 at j | change Fin 2 at j | change Fin 16 at j
      fin_cases j <;> rfl
  right_inv raw := by
    apply Prod.ext
    · funext g
      fin_cases g <;> rfl
    · apply Prod.ext
      · funext g p
        fin_cases g <;> fin_cases p <;> rfl
      · funext j
        fin_cases j <;> rfl

/-- The original physical report tables and lower-track indices have the
normalized honest branch weights of the chronological strict decoder. -/
theorem useBankNativeAcceptedCoeff_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) :
    (∑ raw : CCZGlobalPreparationLayout.UseBankReports v × (Fin 3 → Fin 2 → Report v),
      ‖nativeAcceptedCoeff split tracks π aux initial (useBankRawRecord raw.1) raw.2‖ ^ 2) = 1 := by
  let e := (useBankRawRecordEquiv v).prodCongr (Equiv.refl (Fin 3 → Fin 2 → Report v))
  exact (Equiv.sum_comp e (fun x => ‖nativeAcceptedCoeff split tracks π aux initial x.1 x.2‖ ^ 2)).trans
    (nativeAcceptedCoeff_total split tracks π aux initial)

/-- The two lower tracks of the actually selected controlled member remain
as basis labels in its full physical bank. -/
def useBankLowerSlot (selected : Fin 3 → Bool) (g : Fin 3) (r : Fin 2) : UseBankPacket :=
  .inr (.inr (.inl (g,((selected g,false,true,r),1))))

noncomputable def useBankLowerReport {v : ℕ} (selected : Fin 3 → Bool)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) (g : Fin 3) (r : Fin 2) : Report v :=
  a (useBankPacketIndex (useBankLowerSlot selected g r))

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3)

/-- The lower output report in the controlled Bell coefficient is read
from the original packet coordinate saved by the whole-bank branch. -/
theorem useControlledSpectators_lower {Ref : Type*}
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (x : Qubits ambient) (r : Fin 2) :
    (P.useControlledSpectators node member split tracks i g memory
      (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2).1 (tracks.symm (true,r)) =
      useBankLowerReport (member node i) (ambientPacketBasis (P.useBankPlace node member i) x).1 g r := by
  funext p
  unfold useBankLowerReport
  rw [ambientPacketBasis_used,P.useBankPlace_packet]
  change packetBit (x (P.place (useControlledOutputPacket node member tracks i g (tracks.symm (true,r)),finProdFinEquiv p))) =
    packetBit (x (P.place (node.useBankPacket member i (useBankLowerSlot (member node i) g r),finProdFinEquiv p)))
  unfold useControlledOutputPacket
  rw [tracks.apply_symm_apply]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZPreludeState


set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic

/-- Before the first Bell read and the first direct read, propagate the
unconditional CNOT masks at the same physical rows as the public command. -/
theorem nativeCCZUsePreludeState_polytime (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} {writes : ℕ}
      (read : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
      (origin : Fin (cczUseReadRoleCount s) → NativeRosterKeyOrigin v roster)
      (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster)
      (state : NativeCCZVerifierState) (context : Str) (keys : RegisterKeys v (cczUseReadRoleCount s)),
      state.pads.length = ambient →
      (∀ r, cczLiveKeys state read origin r = nativePacketKey (keys r)) →
      let result := nativePadStoreWrite (packetKeyAddress read (by positivity))
        (fun r => nativePacketKey (runAddressedCnotKeys id (cczUsePreludeKeyWord s) keys r)) state.pads
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read origin write writeOrigin,context,state.code]) =
        encOpt (some ({state with pads := result}).code) := by
  obtain ⟨transport,hTransport,ht⟩ := nativeCCZUsePreludeKeys_polytime s
  choose part hPart hp using (fun j : Fin 3 => tupField_polytime j)
  let check (w : Str) := true :: transport (tup [part 0 w,part 1 w])
  have hCheck : PolyTimeComputable check := (StringTransducers.prepend_polytime [true]).comp
    (hTransport.comp ((hPart 0).tup2 (hPart 1)))
  obtain ⟨run,hRun,hr⟩ := nativeCCZApplyUsePatch_polytime (reads := cczUseReadRoleCount s)
    (writes := cczUseReadRoleCount s) hCheck
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose cell hCell hc using (fun j : Fin 4 => tupField_polytime j)
  let roles (j : Fin 4) := cell j ∘ field 2
  have hRoles (j : Fin 4) : PolyTimeComputable (roles j) := (hCell j).comp (hField 2)
  let same (w : Str) := tup [roles 0 w,roles 1 w,roles 0 w,roles 1 w]
  have hSame : PolyTimeComputable same := by
    apply tuple_polytime [roles 0,roles 1,roles 0,roles 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hRoles _
  refine ⟨fun w => run (tup [field 0 w,field 1 w,same w,field 0 w,field 4 w]),hRun.comp
    (tuple_polytime [field 0,field 1,same,field 0,field 4] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hSame
    · exact hField 0
    · exact hField 4
  intro v ambient roster writes read origin write writeOrigin state context keys hLen hKeys result
  let before := tup (List.ofFn (cczLiveKeys state read origin))
  let after (r : Fin (cczUseReadRoleCount s)) := nativePacketKey (runAddressedCnotKeys id (cczUsePreludeKeyWord s) keys r)
  let con := cczPlacedKeyContext read origin write writeOrigin
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,con,context,state.code]
  let w := tup (List.ofFn a)
  let b : Fin 4 → Str := ![packetRows read,tup (List.ofFn fun r => (origin r).code),
    packetRows write,tup (List.ofFn fun r => (writeOrigin r).code)]
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hB (j : Fin 4) : roles j w = b j := (congrArg (cell j) (hA 2)).trans (hc j b)
  have hSame' : same w = cczPlacedKeyContext read origin read origin := by
    change tup [roles 0 w,roles 1 w,roles 0 w,roles 1 w] = _
    rw [show roles 0 w = b 0 from hB 0,show roles 1 w = b 1 from hB 1]
    rfl
  have hLive : before = nativePacketKeys keys := by
    change tup (List.ofFn (cczLiveKeys state read origin)) = _
    exact congrArg (tup ∘ List.ofFn) (funext hKeys)
  have hAt : check (tup [unary (3*7^v),before,before]) = encOpt ((some after).map (tup ∘ List.ofFn)) := by
    change true :: transport (tup [part 0 (tup [unary (3*7^v),before,before]),part 1 (tup [unary (3*7^v),before,before])]) = _
    rw [show part 0 (tup [unary (3*7^v),before,before]) = unary (3*7^v) from hp 0 ![unary (3*7^v),before,before],
      show part 1 (tup [unary (3*7^v),before,before]) = before from hp 1 ![unary (3*7^v),before,before],hLive,ht]
    rfl
  change run (tup [field 0 w,field 1 w,same w,field 0 w,field 4 w]) = _
  rw [show field 0 w = unary (3*7^v) from hA 0,show field 1 w = tup roster from hA 1,hSame',
    show field 4 w = state.code from hA 4]
  exact hr read origin read origin state (unary (3*7^v)) (some after) hLen hAt

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlQuotient


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZKeyState

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection

variable {v : ℕ}

/-- Erase only the decoded control bit of every completed original
gadget. The selected physical member remains available for placements. -/
def forgetPrivateBefore (cells : ℕ) (s : NativeCCZKeyState v) : NativeCCZKeyState v :=
  {s with controls := s.controls.mapIdx (fun i word => if i < cells then [false,word.getD 1 false] else word)}

theorem forgetPrivateBefore_cells (cells : ℕ) (s : NativeCCZKeyState v) :
    (s.forgetPrivateBefore cells).controls.length = s.controls.length := List.length_mapIdx

theorem forgetPrivateBefore_member (cells : ℕ) (s : NativeCCZKeyState v) (node : ℕ) (i : Fin 14) (g : Fin 3) :
    (s.forgetPrivateBefore cells).verifierState.member node i g = s.verifierState.member node i g := by
  let a := NativeCCZVerifierState.controlIndex node i g
  change ((((s.forgetPrivateBefore cells).controls[a]?).getD []).getD 1 false) = ((s.controls[a]?.getD []).getD 1 false)
  rw [forgetPrivateBefore,List.getElem?_mapIdx]
  cases h : s.controls[a]? with
  | none => rfl
  | some word => by_cases hcell : a < cells <;> simp [hcell]

theorem forgetPrivateBefore_private (cells : ℕ) (s : NativeCCZKeyState v) (node : ℕ) (i : Fin 14) (g : Fin 3)
    (h : cells ≤ NativeCCZVerifierState.controlIndex node i g) :
    (s.forgetPrivateBefore cells).verifierState.privateControl node i g = s.verifierState.privateControl node i g := by
  let a := NativeCCZVerifierState.controlIndex node i g
  have ha : ¬a < cells := not_lt_of_ge h
  change ((((s.forgetPrivateBefore cells).controls[a]?).getD []).getD 0 false) = ((s.controls[a]?.getD []).getD 0 false)
  rw [forgetPrivateBefore,List.getElem?_mapIdx]
  simp [ha]

theorem forgetPrivateBefore_writePads {roles : ℕ} (cells : ℕ) (s : NativeCCZKeyState v)
    (indices : Fin roles → ℕ) (keys : RegisterKeys v roles) :
    (s.writePads indices keys).forgetPrivateBefore cells = (s.forgetPrivateBefore cells).writePads indices keys := rfl

theorem forgetPrivateBefore_writeControl (cells : ℕ) (s : NativeCCZKeyState v) (i : ℕ) (bits : Str) (h : cells ≤ i) :
    (s.writeControl i bits).forgetPrivateBefore cells = (s.forgetPrivateBefore cells).writeControl i bits := by
  unfold forgetPrivateBefore writeControl
  simp only [List.mapIdx_set,if_neg (not_lt_of_ge h)]

/-- Two actual finite controller tables give the same residual private
state if their past members and their future control cells coincide. -/
theorem forgetPrivateBefore_controls_eq (cells : ℕ) (s t : NativeCCZKeyState v)
    (hLen : s.controls.length = t.controls.length)
    (hPast : ∀ i < cells, ((s.controls[i]?).getD []).getD 1 false = ((t.controls[i]?).getD []).getD 1 false)
    (hFuture : ∀ i, cells ≤ i → s.controls[i]? = t.controls[i]?) :
    (s.forgetPrivateBefore cells).controls = (t.forgetPrivateBefore cells).controls := by
  apply List.ext_getElem?
  intro i
  simp only [forgetPrivateBefore,List.getElem?_mapIdx]
  by_cases h : i < cells
  · simp only [if_pos h]
    by_cases hs : i < s.controls.length
    · have ht : i < t.controls.length := hLen ▸ hs
      have hh := hPast i h
      rw [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht] at hh ⊢
      exact congrArg (fun b => some [false,b]) hh
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hs),List.getElem?_eq_none (hLen ▸ Nat.le_of_not_gt hs)]
  · rw [hFuture i (Nat.le_of_not_gt h)]

/-- The authenticated original table has exactly 42 cells per node.
It can be compared on the original child/control coordinates directly. -/
theorem forgetPrivateBefore_controls_eq_of_nodes (past nodes : ℕ) (s t : NativeCCZKeyState v)
    (hs : s.controls.length = 42*nodes) (ht : t.controls.length = 42*nodes)
    (hPast : ∀ n, n < past → ∀ (i : Fin 14) (g : Fin 3),
      s.verifierState.member n i g = t.verifierState.member n i g)
    (hFuture : ∀ n, past ≤ n → n < nodes → ∀ (i : Fin 14) (g : Fin 3),
      s.controls[NativeCCZVerifierState.controlIndex n i g]? = t.controls[NativeCCZVerifierState.controlIndex n i g]?) :
    (s.forgetPrivateBefore (42*past)).controls = (t.forgetPrivateBefore (42*past)).controls := by
  have hCell (q : ℕ) : ∃ i : Fin 14, ∃ g : Fin 3,
      NativeCCZVerifierState.controlIndex (q/42) i g = q := by
    let m : Fin 42 := ⟨q%42,Nat.mod_lt _ (by decide)⟩
    let e : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
    refine ⟨(e.symm m).1,(e.symm m).2,?_⟩
    change 42*(q/42)+(e ((e.symm m).1,(e.symm m).2)).val = q
    rw [Prod.eta,e.apply_symm_apply,Nat.add_comm]
    exact Nat.mod_add_div q 42
  apply forgetPrivateBefore_controls_eq _ _ _ (hs.trans ht.symm)
  · intro q hq
    have hn : q/42 < past := (Nat.div_lt_iff_lt_mul (by decide : 0 < 42)).2 (by omega)
    obtain ⟨i,g,he⟩ := hCell q
    rw [← he]
    exact hPast _ hn i g
  · intro q hq
    by_cases hFit : q < 42*nodes
    · have hp : past ≤ q/42 := (Nat.le_div_iff_mul_le (by decide : 0 < 42)).2 (by omega)
      have hn : q/42 < nodes := (Nat.div_lt_iff_lt_mul (by decide : 0 < 42)).2 (by omega)
      obtain ⟨i,g,he⟩ := hCell q
      rw [← he]
      exact hFuture _ hp hn i g
    · rw [List.getElem?_eq_none (by rw [hs]; omega),List.getElem?_eq_none (by rw [ht]; omega)]

end QSampVerif.TriorthogonalCCZ.NativeCCZKeyState

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZUseRoundPayload


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

namespace NativeCCZPlacedUse

variable {v reads writes ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads writes ambient roster)

def payload (context : Str) (controlCell : ℕ) : Str :=
  tup [unary (3*7^v),tup roster,P.code,context,unary controlCell]

end NativeCCZPlacedUse

/-- The per-use input keeps the immutable physical context apart from the
current state. All native checks use this payload through the same adapter. -/
theorem nativeCCZUseReplyArgs_polytime (control : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v reads writes ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads writes ambient roster)
      (context : Str) (cell : ℕ) (state : NativeCCZKeyState v),
      f (tup [P.payload context cell,state.verifierState.code]) =
        if control then P.controlInput context state cell else P.input context state := by
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let payload (j : Fin 5) := field j ∘ pair 0
  have hPayload (j : Fin 5) : PolyTimeComputable (payload j) := (hField j).comp (hPair 0)
  let core := [payload 0,payload 1,payload 2,payload 3,pair 1]
  have hCore (f : Str → Str) (hf : f ∈ core) : PolyTimeComputable f := by
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hPayload 0
    · exact hPayload 1
    · exact hPayload 2
    · exact hPayload 3
    · exact hPair 1
  let fs := core ++ if control then [payload 4] else []
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hCore f hf
    · cases control <;> simp [payload] at hf
      subst f
      exact hPayload 4
  intro v reads writes ambient roster P context cell state
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,P.code,context,unary cell]
  let w := tup [P.payload context cell,state.verifierState.code]
  have h0 : pair 0 w = tup (List.ofFn a) := hp 0 ![P.payload context cell,state.verifierState.code]
  have h1 : pair 1 w = state.verifierState.code := hp 1 ![P.payload context cell,state.verifierState.code]
  have hA (j : Fin 5) : payload j w = a j := (congrArg (field j) h0).trans (hF j a)
  change tup (fs.map fun f => f w) = _
  cases control <;> simp only [fs,core,Bool.false_eq_true,if_false,if_true,List.map_append,List.map_cons,
    List.map_nil,List.append_nil,hA,h1] <;> rfl

noncomputable def NativeCCZPlacedUse.applyOpening {v writes ambient : ℕ} {roster : List Str} (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) writes ambient roster) (s : NativeCCZKeyState v) : NativeCCZKeyState v :=
  s.writePads (packetKeyAddress P.read (by positivity)) (runAddressedCnotKeys id (cczUsePreludeKeyWord stage) (P.readKeys s))

/-- Use the first or second literal CNOT prelude before the subsequent
feedback check, while preserving the original immutable request. -/
theorem nativeCCZUsePreludedStep_polytime (stage : Fin 10) {reply : Str → Str} (hReply : PolyTimeComputable reply) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v writes ambient : ℕ} {roster : List Str}
        (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) writes ambient roster)
        (context : Str) (cell : ℕ) (s : NativeCCZKeyState v), s.pads.length = ambient →
        f (tup [P.payload context cell,s.verifierState.code]) =
          reply (tup [P.payload context cell,(P.applyOpening stage s).verifierState.code]) := by
  obtain ⟨args,hArgs,hA⟩ := nativeCCZUseReplyArgs_polytime false
  obtain ⟨openingFn,hPrelude,hP⟩ := nativeCCZUsePreludeState_polytime stage
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hReply
  obtain ⟨payload,hPayload,hp⟩ := tupField_polytime (0 : Fin 2)
  let init := openingFn ∘ args
  have hInit : PolyTimeComputable init := hPrelude.comp hArgs
  refine ⟨fun w => bind (tup [payload w,init w]),hBind.comp (hPayload.tup2 hInit),?_⟩
  intro v writes ambient roster P context cell s hLen
  let p := P.payload context cell
  let w := tup [p,s.verifierState.code]
  have hPayload' : payload w = p := hp ![p,s.verifierState.code]
  have hArgs' : args w = P.input context s := hA P context cell s
  have hLength : s.verifierState.pads.length = ambient := by simpa [NativeCCZKeyState.verifierState] using hLen
  have hInit' : init w = encOpt (some (P.applyOpening stage s).verifierState.code) := by
    change openingFn (args w) = _
    rw [hArgs']
    have he := hP P.read P.readOrigin P.write P.writeOrigin s.verifierState context (P.readKeys s)
      hLength (s.live_verifierState P.read P.readOrigin)
    change openingFn (P.input context s) = _ at he
    rw [he]
    simp only [NativeCCZPlacedUse.applyOpening,NativeCCZKeyState.writePads_verifierState]
  change bind (tup [payload w,init w]) = _
  rw [hPayload',hInit',hb]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestDirectZ


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- The two computational-basis reads in the original injection word. -/
def nativeUseZCut (z : Fin 2) : Fin 10 := ![5,7] z

theorem nativeUseZ_count (z : Fin 2) :
    nativeUseWorkingCount (nativeUseZCut z).succ + 1 = nativeUseWorkingCount (nativeUseZCut z).castSucc := by
  fin_cases z <;> rfl

namespace CCZTreeNode

/-- A direct Z read removes the last working packet and leaves each original
address in the shorter working prefix untouched. -/
theorem useWorkingBank_directZ_next {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (z : Fin 2) (j : Fin (nativeUseWorkingCount (nativeUseZCut z).succ)) :
    node.useWorkingBank member i (nativeUseZCut z).castSucc (j.castSucc.cast (nativeUseZ_count z)) =
      node.useWorkingBank member i (nativeUseZCut z).succ j := by
  fin_cases z
  · change Fin 4 at j
    fin_cases j <;> rfl
  · change Fin 3 at j
    fin_cases j <;> rfl

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (z : Fin 2)

/-- The original direct Z command reads the last live packet in full. -/
noncomputable def useDirectZPlace : Fin 1 × Fin (3*7^v) ↪ Fin ambient where
  toFun p := P.useWorkingPlace node member i (nativeUseZCut z).castSucc
    ((Fin.last (nativeUseWorkingCount (nativeUseZCut z).succ)).cast (nativeUseZ_count z),p.2)
  inj' := fun _ _ h => Prod.ext (Subsingleton.elim _ _)
    (congrArg (Prod.snd : Fin (nativeUseWorkingCount (nativeUseZCut z).castSucc) × Fin (3*7^v) → Fin (3*7^v))
      ((P.useWorkingPlace node member i (nativeUseZCut z).castSucc).injective h))

private theorem cvqcPrivate17_useDirectZ_eval :
    packetCliffordEval (cczUseReadGateWord (nativeUseZCut z)) (cczUseReadWord (nativeUseZCut z))
      (P.useReadPlace node member split tracks i (nativeUseZCut z)) =
        nativePacketReadEval .z (P.useDirectZPlace node member i z) := by
  fin_cases z <;> rfl

private theorem cvqcPrivate17_useDirectZ_snoc (x : Qubits ambient) :
    (ambientPacketBasis (P.useWorkingPlace node member i (nativeUseZCut z).castSucc) x).1 ∘
      (finCongr (nativeUseZ_count z)) =
      Fin.snoc (ambientPacketBasis (P.useWorkingPlace node member i (nativeUseZCut z).succ) x).1
        ((ambientPacketBasis (P.useDirectZPlace node member i z) x).1 0) := by
  funext j p
  refine Fin.lastCases ?_ (fun r => ?_) j
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc,Function.comp_apply,ambientPacketBasis_used,ambientPacketBasis_used]
    unfold useWorkingPlace CCZTreeNode.placePackets
    change packetBit (x (P.place (node.useWorkingBank member i (nativeUseZCut z).castSucc
      (r.castSucc.cast (nativeUseZ_count z)),finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (nativeUseZCut z).succ r,finProdFinEquiv p)))
    rw [node.useWorkingBank_directZ_next member i z]

/-- Each original Z command has its strict raw-report branch factor in
front of the authenticated logical trailing-packet read. Other physical
coordinates can contribute arbitrary reference amplitudes. -/
theorem useDirectZCommand_honestFactor {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseZCut z).succ+1))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseZCut z).succ+1) → Ref → ℂ) (x : Qubits ambient) :
    let s := nativeUseZCut z
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
    let b := nativeRawPacket (HonestSourceEval.evalReport E (1*(3*7^v)) x) (0 : Fin 1)
    let a := (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1
    runLayered E.circ (fun y => encodeRegister v _ π keys ψ
      ((ambientPacketBasis (P.useWorkingPlace node member i s.castSucc) y).1 ∘ finCongr (nativeUseZ_count z)) (memory y)) x =
    match decodeRawZ (strictDecZ (Steane.checks v)) π (keys (Fin.last _)) b with
    | none => 0
    | some label => zBranchScale v (keys (Fin.last _)) b *
        encodeRegister v _ π (fun j => keys j.castSucc) (logicalReadLast .z label ψ) a (memory x) := by
  intro s E b a
  let R := P.useDirectZPlace node member i z
  let F := nativePacketReadEval .z R
  have he : E = F := P.cvqcPrivate17_useDirectZ_eval node member split tracks i z
  have hCircuit : (E.circ : Layered ambient) = [] := by
    have h := congrArg Prod.fst (EvalCircuit.restrictWires_congr (ambient := ambient)
      (show E.N = ambient from rfl) (show F.N = ambient from rfl) he)
    exact h
  have hb : b = (ambientPacketBasis R x).1 0 := by
    have hReport : HonestSourceEval.evalReport E (1*(3*7^v)) x = HonestSourceEval.evalReport F (1*(3*7^v)) x :=
      EvalCircuit.evalReport_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl) he _ x
    have h := packetCliffordEval_rawPacket_of_length R [] [0] (show ([0] : List (Fin 1)).length = 1 from rfl) x (0 : Fin 1)
    exact (congrArg (fun w => nativeRawPacket w (0 : Fin 1)) hReport).trans h
  rw [hCircuit]
  change encodeRegister v _ π keys ψ ((ambientPacketBasis (P.useWorkingPlace node member i s.castSucc) x).1 ∘
    finCongr (nativeUseZ_count z)) (memory x) = _
  rw [P.cvqcPrivate17_useDirectZ_snoc node member i z,← hb]
  exact (physicalReadLast_eq_basisAmplitude .z b (encodeRegister v _ π keys ψ) a (memory x)).symm.trans
    (physicalReadLast_z π keys ψ b a (memory x))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestLaterH


set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- The mandatory Hadamard rounds after the first injection prelude. -/
def nativeUseLaterHCut (g : Fin 3) : Fin 10 := ![2,4,9] g

def nativeUseLaterHSite (g : Fin 3) : Fin (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) :=
  ⟨(![1,1,2] : Fin 3 → ℕ) g,by fin_cases g <;> decide⟩

def nativeUseLaterHNext (g : Fin 3) : Fin (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) ≃
    Fin (nativeUseWorkingCount (nativeUseLaterHCut g).succ) :=
  finCongr (by fin_cases g <;> rfl)

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (g : Fin 3)

/-- At each later H, both endpoints of its original allocated pair are
still outside the current working register. -/
theorem useWorkingBank_ne_laterH (r : Fin (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc)) (s : Fin 2) :
    node.useWorkingBank member i (nativeUseLaterHCut g).castSucc r ≠ .inr (node,CCZNodeAuxPacket.useH i g.succ s) := by
  intro h
  have he : (i,useBankWorkingRole (member node i) (nativeUseLaterHCut g).castSucc r) =
      ((i,Sum.inr (Sum.inl (g.succ,s))) : Fin 14 × UseBankPacket) := node.useBankPacket_injective member h
  have hr := congrArg Prod.snd he
  fin_cases g
  · change Fin 5 at r
    fin_cases r <;> cases hr
  · change Fin 5 at r
    fin_cases r <;> cases hr
  · change Fin 3 at r
    fin_cases r <;> cases hr

theorem useWorkingBank_laterH_next (r : Fin (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc)) :
    node.useWorkingBank member i (nativeUseLaterHCut g).succ (nativeUseLaterHNext g r) =
      if r = nativeUseLaterHSite g then .inr (node,CCZNodeAuxPacket.useH i g.succ 1)
      else node.useWorkingBank member i (nativeUseLaterHCut g).castSucc r := by
  fin_cases g
  · change Fin 5 at r
    fin_cases r <;> rfl
  · change Fin 5 at r
    fin_cases r <;> rfl
  · change Fin 3 at r
    fin_cases r <;> rfl

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (g : Fin 3)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

/-- Actual live working data and the independent later Bell resource. -/
noncomputable def laterUseHPlacement : NativeHadamardPlacement v (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) ambient where
  working := P.useWorkingPlace node member i (nativeUseLaterHCut g).castSucc
  resource := P.originalUseHadamardPairPlace node member i g.succ
  site := nativeUseLaterHSite g
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨j,w⟩,h⟩ ⟨⟨s,k⟩,hr⟩
    exact node.useWorkingBank_ne_laterH member i g j s (congrArg Prod.fst (P.place.injective (h.trans hr.symm)))

private theorem cvqcPrivate18_laterUseH_output (x : Qubits ambient) :
    (P.laterUseHPlacement node member i g).outputReport x =
      (ambientPacketBasis (P.useWorkingPlace node member i (nativeUseLaterHCut g).succ) x).1 ∘ nativeUseLaterHNext g := by
  let H := P.laterUseHPlacement node member i g
  funext r p
  change Function.update (ambientPacketBasis H.working x).1 (nativeUseLaterHSite g)
      ((ambientPacketBasis H.resource x).1 1) r p = _
  rw [Function.comp_apply,ambientPacketBasis_used]
  have h := node.useWorkingBank_laterH_next member i g r
  by_cases hr : r = nativeUseLaterHSite g
  · rw [hr,Function.update_self,ambientPacketBasis_used]
    rw [if_pos hr] at h
    change packetBit (x (P.place (.inr (node,CCZNodeAuxPacket.useH i g.succ 1),finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (nativeUseLaterHCut g).succ
        (nativeUseLaterHNext g (nativeUseLaterHSite g)),finProdFinEquiv p)))
    rw [← hr,h]
  · rw [Function.update_of_ne hr,ambientPacketBasis_used]
    rw [if_neg hr] at h
    change packetBit (x (P.place (node.useWorkingBank member i (nativeUseLaterHCut g).castSucc r,finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (nativeUseLaterHCut g).succ (nativeUseLaterHNext g r),finProdFinEquiv p)))
    rw [h]

private theorem cvqcPrivate18_laterUseH_eval :
    packetCliffordEval (cczUseReadGateWord (nativeUseLaterHCut g)) (cczUseReadWord (nativeUseLaterHCut g))
      (P.useReadPlace node member split tracks i (nativeUseLaterHCut g)) =
        nativeBellReadEval (pairs := 1) (P.laterUseHPlacement node member i g).bell := by
  fin_cases g <;>
    first | rfl | (
      congr 1
      apply Function.Embedding.ext
      rintro ⟨r,j⟩
      fin_cases r
      · first | rfl | (
          apply congrArg (fun p : CCZTreePacket depth => P.place (p,j))
          symm
          exact node.useWorkingBank_eq_active member i _ _)
      · change P.place (.inr (node,(if member node 0 0 then _ else _)),j) = _
        split <;> rfl)

/-- Each of the three later physical H groups performs the chronological
logical H, with zero amplitude on strict rejection and the exact original
recipient pad on the actual next working register otherwise. -/
theorem laterUseHCommand_honestFactor {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) → Ref → ℂ)
    (hMemory : ∀ y, memory ((P.laterUseHPlacement node member i g).untouchedBase
      (ambientPacketBasis (P.laterUseHPlacement node member i g).bell y).2) = memory y) (x : Qubits ambient) :
    let s := nativeUseLaterHCut g
    let H := P.laterUseHPlacement node member i g
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
    let w := HonestSourceEval.evalReport E (2*(3*7^v)) x
    let raw : BellRecord v := (nativeRawPacket w (0 : Fin 2),nativeRawPacket w (1 : Fin 2))
    let a := (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ∘ nativeUseLaterHNext g
    runLayered E.circ (fun y => encodeRegister v _ π keys ψ (ambientPacketBasis H.working y).1 (memory y) *
      encryptedHadamardResource v π first second ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)) x =
    match decodeBell v π (keys H.site) first raw with
    | none => 0
    | some b => authenticatedHadamardCoeff v π (keys H.site) first second raw b *
        encodeRegister v _ π (Function.update keys H.site (absorbLogicalFrame π second b.1 b.2))
          (logicalHadamardAt H.site ψ) a (memory x) := by
  intro s H E w raw a
  let F := nativeBellReadEval (pairs := 1) H.bell
  have he : E = F := P.cvqcPrivate18_laterUseH_eval node member i g split tracks
  have hCircuit : (E.circ : Layered ambient) = (F.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr (ambient := ambient)
      (show E.N = ambient from rfl) (show F.N = ambient from rfl) he)
  have hRaw : raw = ((ambientPacketBasis H.bell x).1 0,(ambientPacketBasis H.bell x).1 1) := by
    have hReport : HonestSourceEval.evalReport E (2*(3*7^v)) x = HonestSourceEval.evalReport F (2*(3*7^v)) x :=
      EvalCircuit.evalReport_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl) he _ x
    have h := congrFun (nativeBellReadEval_rawPairs H.bell x) (0 : Fin 1)
    change raw = _
    change nativeBellRawPair (HonestSourceEval.evalReport E (2*(3*7^v)) x) (0 : Fin 1) = _
    rw [hReport]
    exact h
  have hA : a = H.outputReport x := (P.cvqcPrivate18_laterUseH_output node member i g x).symm
  change @runLayered ambient (E.circ : Layered ambient) _ x = _
  rw [hCircuit,hRaw,hA]
  exact (H.run_honestPhysical memory π first second (encodeRegister v _ π keys ψ) hMemory x).trans
    (physicalHadamardAt_factor v _ π keys H.site first second _ ψ _ _)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalPacketKeys


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode Distillation HonestSourceEval

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

theorem roster_length : P.roster.length = (cczGlobalJobs depth before after).length := by
  simp [CCZGlobalPreparationLayout.roster,preparationSelectedRosterBank]

/-- Recover the exact private key at a packet position of the original
accepted global roster. The same record also provides the quantum wires. -/
noncomputable def originalKeyAt (job : Fin (cczGlobalJobs depth before after).length)
    (row : Fin ((cczGlobalJobs depth before after)[job]).logicalWires) (first height : ℕ)
    (hFit : first+4^height ≤ ((cczGlobalJobs depth before after)[job]).realCopies depth)
    (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) : NativeRosterKeyOrigin v P.roster := by
  let jobs := cczGlobalJobs depth before after
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  let j : Fin P.roster.length := Fin.cast P.roster_length.symm job
  refine ⟨jobs[job],L.distillationBank P.keys,first,height,j,row,?_,?_,?_,?_⟩
  · have hAt := preparationRosterLeafPlacement_at v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
    change P.roster[j.val]? = some (tup (preparationSelectedRunBank jobs[job] v P.base L.first P.copies P.keys L.selected)) at hAt
    rw [List.getElem?_eq_getElem j.isLt,Option.some.injEq] at hAt
    exact hAt.trans (L.distillationBank_encode P.keys).symm
  · rw [L.distillationBank_length]
    exact hFit.trans_eq (preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job).symm
  · exact L.distillationBank_enough P.keys (preparationRosterLeafPlacement_keyWidth v depth P.bits P.base ambient P.sourceRounds
      P.π jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job)
  · exact L.distillationBank_digits P.keys hDigits

private theorem cvqcPrivate19_originalKeyAt_code (job : Fin (cczGlobalJobs depth before after).length)
    (row : Fin ((cczGlobalJobs depth before after)[job]).logicalWires) (first height : ℕ)
    (hFit : first+4^height ≤ ((cczGlobalJobs depth before after)[job]).realCopies depth)
    (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    (P.originalKeyAt job row first height hFit hDigits).code =
      tup [((cczGlobalJobs depth before after)[job]).code,unary first,unary (4^height),unary job.val,unary row.val] := rfl

private theorem cvqcPrivate19_aux_not_ccz (s : CCZPreparedAuxPacket) : s.kind ≠ .ccz := by
  rcases s with a | (a | (a | a)) <;> simp [CCZPreparedAuxPacket.kind]

/-- Translate each identifier from the actual CCZ tree role chart to its
matching accepted raw terminal record, including selected leaf copies. -/
noncomputable def originalPacketKey (p : CCZTreePacket depth) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    NativeRosterKeyOrigin v P.roster :=
  match p with
  | .inl (leaf,r) =>
    let job := cczGlobalLeafJob depth before after
    let h : (cczGlobalJobs depth before after)[job] = .ccz := cczGlobalLeafJob_kind depth before after
    P.originalKeyAt job (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r) leaf.val 0
      (by rw [h]; exact leaf.isLt) hDigits
  | .inr (node,p) =>
    let s := cczPreparedAuxPacketEquiv p
    let job := cczGlobalAuxJob before after node s
    let h : (cczGlobalJobs depth before after)[job] = s.kind := cczGlobalAuxJob_kind before after node s
    P.originalKeyAt job (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) s.packet) 0 depth
      (by rw [h,PreparationTreeKind.realCopies_of_four s.kind depth (cvqcPrivate19_aux_not_ccz s)]; simp) hDigits

theorem originalPacketKey_code (p : CCZTreePacket depth) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    (P.originalPacketKey p hDigits).code = (cczTreeOriginalKeyId before after p).code := by
  rcases p with ⟨leaf,r⟩ | ⟨node,p⟩
  · simp only [originalPacketKey,cvqcPrivate19_originalKeyAt_code,cczTreeOriginalKeyId,CCZOriginalPacketKeyId.code]
    let job := cczGlobalLeafJob depth before after
    change tup [((cczGlobalJobs depth before after)[job]).code,unary leaf.val,unary (4^0),unary job.val,unary r.val] = _
    rw [show ((cczGlobalJobs depth before after)[job]).code = PreparationTreeKind.ccz.code from
      congrArg PreparationTreeKind.code (cczGlobalLeafJob_kind depth before after)]
  · simp only [originalPacketKey,cvqcPrivate19_originalKeyAt_code,Fin.val_cast,cczTreeOriginalKeyId,CCZOriginalPacketKeyId.code,
      cczUseAuxKeyId,cczGlobalAuxJob_val,firstNodeJob]
    rw [show (cczGlobalJobs depth before after)[cczGlobalAuxJob before after node (cczPreparedAuxPacketEquiv p)] =
      (cczPreparedAuxPacketEquiv p).kind from cczGlobalAuxJob_kind before after node (cczPreparedAuxPacketEquiv p)]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end


