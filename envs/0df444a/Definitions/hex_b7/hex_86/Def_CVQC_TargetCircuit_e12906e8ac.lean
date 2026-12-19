-- Prove2me | Definitions.hex_b7.hex_86.Def_CVQC_TargetCircuit_e12906e8ac
-- name    : CVQC_TargetCircuit_e12906e8ac
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:32:20.527879+00:00
-- url     : https://prove2.me/theorems/b7866806-558a-5ebd-8b37-2d5daa3db6c9
-- title:
--   Target CCZ Key Seed
-- statement:
--   - **Target CCZ Key Seed.** The initial state is local to a single target injection. The first three incoming roles contain the retained Section 10 magic triple; the last three contain the actual current target operands.
--   - **Target CCZ Replay Request.** Pack the fixed target injection inputs once. Each replay record provides the literal chronological stage and its original raw reply.
--   - **Target CCZ Survivors.** The literal output of the target injection remains on the two selected upper gadget endpoints and the final Hadamard endpoint.
--   - **Target CCZ Completion.** Return the original physical endpoints of the three surviving target packets with the actual pads in the completed native key state.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetCCZKeySeed](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZKeySeed.lean), [Lem_QSampVerif_ProtocolTargetCCZReplayRequest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZReplayRequest.lean), [Lem_QSampVerif_ProtocolTargetCCZSurvivors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZSurvivors.lean), [Lem_QSampVerif_ProtocolTargetCCZCompletion](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZCompletion.lean), [Lem_QSampVerif_ProtocolTargetCCZLivePackets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZLivePackets.lean), [Lem_QSampVerif_ProtocolTargetCCZTypedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZTypedReplay.lean), [Lem_QSampVerif_ProtocolTargetNativeCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativeCommands.lean), [Lem_QSampVerif_ProtocolTargetCCZAcceptedAuxiliary](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZAcceptedAuxiliary.lean), [Lem_QSampVerif_ProtocolTargetCCZAdvance](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZAdvance.lean), [Lem_QSampVerif_ProtocolTargetCCZLocalBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZLocalBank.lean), [Lem_QSampVerif_ProtocolTargetLiveLookup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetLiveLookup.lean), [Lem_QSampVerif_ProtocolTargetNativeReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativeReply.lean), [Lem_QSampVerif_ProtocolTargetPreparedPackets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPreparedPackets.lean), [Lem_QSampVerif_ProtocolTargetRetainedKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetRetainedKeys.lean), [Lem_QSampVerif_ProtocolTargetCCZAcceptedGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZAcceptedGeometry.lean), [Lem_QSampVerif_ProtocolTargetCCZRootPackets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZRootPackets.lean), [Lem_QSampVerif_ProtocolTargetCCZSharedReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZSharedReadout.lean), [Lem_QSampVerif_ProtocolTargetLiveH](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetLiveH.lean), [Lem_QSampVerif_ProtocolTargetPreparedTable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPreparedTable.lean), [Lem_QSampVerif_ProtocolTargetCCZLiveGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZLiveGeometry.lean), [Lem_QSampVerif_ProtocolTargetCCZPaddedDecode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZPaddedDecode.lean), [Lem_QSampVerif_ProtocolTargetLiveReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetLiveReplay.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZKeySeed.lean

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

import Definitions.hex_52.hex_e3.Def_CVQC_TargetCircuit_dbf5398667
import Definitions.hex_a8.hex_ff.Def_CVQC_CCZ_a272d04878
import Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb
import Definitions.hex_2a.hex_73.Def_CVQC_QuantumCircuits_adf97e4abc
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_1d.hex_69.Def_CVQC_QuantumCircuits_f7c50dca3e
import Definitions.hex_6c.hex_f3.Def_CVQC_Protocol_d5478aff05
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZKeySeed


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode TriorthogonalCCZ

/-- The initial state is local to a single target injection. The first
three incoming roles contain the retained Section 10 magic triple; the
last three contain the actual current target operands. -/
def targetCCZInitialKeyState {v ambient : ℕ} (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient)
    (keys : RegisterKeys v 6) : NativeCCZKeyState v :=
  (NativeCCZKeyState.initial ambient 1).writePads (packetKeyAddress place (by positivity)) keys

theorem targetCCZInitialKeyState_padsLength {v ambient : ℕ} (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient)
    (keys : RegisterKeys v 6) : (targetCCZInitialKeyState place keys).pads.length = ambient := by
  rw [targetCCZInitialKeyState,NativeCCZKeyState.writePads_length]
  exact List.length_replicate

theorem targetCCZInitialKeyState_fits {v ambient : ℕ} (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient)
    (keys : RegisterKeys v 6) :
    (targetCCZInitialKeyState place keys).verifierState.Fits ambient 1 (3*7^v) := by
  apply NativeCCZKeyState.verifierState_fits
  · exact targetCCZInitialKeyState_padsLength place keys
  · exact List.length_replicate
  · intro b hb
    change b ∈ List.replicate 42 ([] : Str) at hb
    have he := List.eq_of_mem_replicate hb
    simp [he]

/-- Every incoming slot reads its current key, even if a fallback
identifier on that physical slot was assigned earlier in the protocol. -/
theorem targetCCZInitialKeyState_live {v ambient : ℕ} {roster : List Str}
    (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (r : Fin 6) :
    (targetCCZInitialKeyState place keys).live place fallback r = keys r := by
  let indices := packetKeyAddress place (by positivity)
  let initial := NativeCCZKeyState.initial (v := v) ambient 1
  let put (pads : List (Option (Pad (Positions v)))) (j : Fin 6) := pads.set (indices j) (some (keys j))
  have hIndices : Function.Injective indices := packetKeyAddress_injective place (by positivity)
  have hKeep (rs : List (Fin 6)) (pads : List (Option (Pad (Positions v))))
      (hMiss : ∀ j ∈ rs, indices j ≠ indices r) :
      (rs.foldl put pads)[indices r]? = pads[indices r]? := by
    induction rs generalizing pads with
    | nil => rfl
    | cons j rest ih =>
      rw [List.foldl_cons,ih _ (fun a ha => hMiss a (List.mem_cons_of_mem _ ha))]
      change (pads.set (indices j) (some (keys j)))[indices r]? = pads[indices r]?
      exact List.getElem?_set_ne (hMiss j List.mem_cons_self)
  have hTrack (rs : List (Fin 6)) (hn : rs.Nodup) (hr : r ∈ rs) (pads : List (Option (Pad (Positions v))))
      (hi : indices r < pads.length) : (rs.foldl put pads)[indices r]? = some (some (keys r)) := by
    induction rs generalizing pads with
    | nil => contradiction
    | cons j rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [hKeep _ _ (fun a ha he => (List.nodup_cons.mp hn).1 (hIndices he ▸ ha))]
        exact List.getElem?_set_self hi
      · exact ih (List.nodup_cons.mp hn).2 hr (put pads j) (by simpa only [put,List.length_set] using hi)
  have hAt : (List.finRange 6 |>.foldl put initial.pads)[indices r]? = some (some (keys r)) :=
    hTrack _ (List.nodup_finRange 6) (List.mem_finRange r) initial.pads
      (by
        change (place (r,⟨0,by positivity⟩)).val < (List.replicate ambient (none : Option (Pad (Positions v)))).length
        rw [List.length_replicate]
        exact (place (r,⟨0,by positivity⟩)).isLt)
  change ((List.finRange 6 |>.foldl put initial.pads)[indices r]?.getD none).getD _ = _
  rw [hAt]
  rfl

/-- Seed the native key replay directly from the six currently active
address/key records and a fresh three-control arena. -/
theorem targetCCZInitialKeyState_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6),
      f (tup [unary ambient,tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r))]) =
        (targetCCZInitialKeyState place keys).verifierState.code := by
  obtain ⟨start,hStart,hs⟩ := nativeCCZInitialState_polytime
  obtain ⟨put,hPut,hp⟩ := nativePadStoreWrite_polytime 6
  obtain ⟨addresses,hAddresses,ha⟩ := targetPacketRecordAddresses_polytime
  obtain ⟨indices,hIndices,hi⟩ := packetKeyAddresses_polytime 6
  obtain ⟨pad,hPad,hpad⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨collect,hCollect,hc⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hPad)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  let initial (w : Str) := start (tup [field 0 w,one w])
  have hInitial : PolyTimeComputable initial := hStart.comp ((hField 0).tup2 hOne)
  let oldPads := field 0 ∘ initial
  let controls := field 1 ∘ initial
  have hOldPads : PolyTimeComputable oldPads := (hField 0).comp hInitial
  have hControls : PolyTimeComputable controls := (hField 1).comp hInitial
  let slots := indices ∘ addresses ∘ field 1
  have hSlots : PolyTimeComputable slots := hIndices.comp (hAddresses.comp (hField 1))
  let seeds := collect ∘ field 1
  have hSeeds : PolyTimeComputable seeds := hCollect.comp (hField 1)
  let next (w : Str) := put (tup [slots w,seeds w,oldPads w])
  have hNext : PolyTimeComputable next := by
    apply hPut.comp
    apply tuple_polytime [slots,seeds,oldPads]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hSlots
    · exact hSeeds
    · exact hOldPads
  refine ⟨fun w => tup [next w,controls w],hNext.tup2 hControls,?_⟩
  intro v ambient place keys
  let record (r : Fin 6) := targetLivePacket (fun j => place (r,j)) (keys r)
  let w := tup [unary ambient,tup (List.ofFn record)]
  have h0 : field 0 w = unary ambient := hF 0 ![unary ambient,tup (List.ofFn record)]
  have h1 : field 1 w = tup (List.ofFn record) := hF 1 ![unary ambient,tup (List.ofFn record)]
  let init := NativeCCZVerifierState.initial ambient 1
  have hInitial' : initial w = init.code := by
    change start (tup [field 0 w,one w]) = _
    rw [h0,show one w = unary 1 by simp [one,StringTransducers.rewriteBits,unary],hs]
  have hPads' : oldPads w = tup init.pads := (congrArg (field 0) hInitial').trans (hF 0 ![tup init.pads,tup init.controls])
  have hControls' : controls w = tup init.controls := (congrArg (field 1) hInitial').trans (hF 1 ![tup init.pads,tup init.controls])
  let first := packetKeyAddress place (by positivity)
  have hSlots' : slots w = tup (List.ofFn fun r => unary (first r)) := by
    change indices (addresses (field 1 w)) = _
    rw [h1]
    let pairs (r : Fin 6) := (wireList (List.ofFn fun j => place (r,j)),nativePacketKey (keys r))
    have hadd : addresses (tup (List.ofFn record)) = packetRows place := by
      simpa only [record,targetLivePacket,List.map_ofFn,Function.comp_def,packetRows,pairs] using ha (List.ofFn pairs)
    rw [hadd]
    exact hi place (by positivity)
  have hSeeds' : seeds w = nativePacketKeys keys := by
    change collect (field 1 w) = _
    rw [h1,hc]
    have hKey (r : Fin 6) : pad (record r) = nativePacketKey (keys r) :=
      hpad ![wireList (List.ofFn fun j => place (r,j)),nativePacketKey (keys r)]
    change (List.ofFn record).flatMap (fun s => selfDelim (pad s)) = (List.ofFn fun r => nativePacketKey (keys r)).flatMap selfDelim
    rw [List.ofFn_eq_map,List.ofFn_eq_map,List.flatMap_map,List.flatMap_map]
    exact List.flatMap_congr (fun r _ => congrArg selfDelim (hKey r))
  change tup [put (tup [slots w,seeds w,oldPads w]),controls w] = _
  rw [hSlots',hSeeds',hPads',hControls',nativePacketKeys,hp first _ init.pads (by
    intro r
    change (place (r,⟨0,by positivity⟩)).val < (List.replicate ambient ([] : Str)).length
    rw [List.length_replicate]
    exact (place (r,⟨0,by positivity⟩)).isLt),targetCCZInitialKeyState,
    NativeCCZKeyState.writePads_verifierState,NativeCCZKeyState.initial_verifierState]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZReplayRequest


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Pack the fixed target injection inputs once. Each replay record
provides the literal chronological stage and its original raw reply. -/
def targetCCZReplayRequestContext (header incoming fallbacks width permutation orders : Str) : Str :=
  tup [header,incoming,fallbacks,width,permutation,orders]

private theorem cvqcPrivate2_constantWord_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Apply the exact normalized native use machine to the corresponding
chronological replay record. Stages outside the ten-cut injection have a
defined rejection result. -/
theorem targetCCZReplayRequest_polytime {request machine : Str → Str}
    (hRequest : PolyTimeComputable request) (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (header incoming fallbacks width permutation orders : Str) (r : ℕ) (raw state : Str),
        f (tup [verifierReplayRecord (targetCCZReplayRequestContext header incoming fallbacks width permutation orders)
          r raw,state]) =
          if r < 10 then machine (request (tup [unary r,tup [header,incoming,fallbacks,width,permutation,raw,orders,state]]))
          else [false] := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose record hRecord hR using (fun j : Fin 3 => tupField_polytime j)
  choose context hContext hC using (fun j : Fin 6 => tupField_polytime j)
  obtain ⟨less,hLess,hl⟩ := ifLt (argument (0 : Fin 1)) (constant 10) (constant 1) (constant 0)
  obtain ⟨lookup,hLookup,hlk⟩ := unaryTupleLookup_polytime
  let item j := record j ∘ pair 0
  have hItem (j : Fin 3) : PolyTimeComputable (item j) := (hRecord j).comp (hPair 0)
  let cell j := context j ∘ item 0
  have hCell (j : Fin 6) : PolyTimeComputable (cell j) := (hContext j).comp (hItem 0)
  let ctxFields := [cell 0,cell 1,cell 2,cell 3,cell 4,item 2,cell 5,pair 1]
  let ctx (w : Str) := tup (ctxFields.map fun f => f w)
  have hCtx : PolyTimeComputable ctx := by
    apply tuple_polytime ctxFields
    intro f hf
    simp only [ctxFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hCell _ | exact hItem _ | exact hPair _
  let execute (w : Str) := machine (request (tup [item 1 w,ctx w]))
  have hExecute : PolyTimeComputable execute := hMachine.comp (hRequest.comp ((hItem 1).tup2 hCtx))
  let selector := less ∘ selfDelim ∘ item 1
  have hSelector : PolyTimeComputable selector := hLess.comp (StringTransducers.selfDelim_polytime.comp (hItem 1))
  refine ⟨fun w => lookup (tup [selector w,tup [[false],execute w]]),
    hLookup.comp (hSelector.tup2 ((cvqcPrivate2_constantWord_polytime [false]).tup2 hExecute)),?_⟩
  intro header incoming fallbacks width perm orders r raw state
  let b : Fin 6 → Str := ![header,incoming,fallbacks,width,perm,orders]
  let d : Fin 3 → Str := ![tup (List.ofFn b),unary r,raw]
  let w := tup [tup (List.ofFn d),state]
  have hD (j : Fin 3) : item j w = d j := (congrArg (record j) (hP 0 ![tup (List.ofFn d),state])).trans (hR j d)
  have hB (j : Fin 6) : cell j w = b j := (congrArg (context j) (hD 0)).trans (hC j b)
  have hSelect : selector w = unary (if r < 10 then 1 else 0) := by
    change less (selfDelim (item 1 w)) = _
    rw [show item 1 w = unary r from hD 1]
    by_cases h : r < 10 <;> simpa [UnaryTupleArithmetic.input,tup,h] using hl ![r]
  have hExec : execute w = machine (request (tup [unary r,tup [header,incoming,fallbacks,width,perm,raw,orders,state]])) := by
    change machine (request (tup [item 1 w,tup [cell 0 w,cell 1 w,cell 2 w,cell 3 w,cell 4 w,item 2 w,cell 5 w,pair 1 w]])) = _
    rw [hD 1,hB,hB,hB,hB,hB,hD 2,hB,show pair 1 w = state from hP 1 ![tup (List.ofFn d),state]]
    rfl
  change lookup (tup [selector w,tup [[false],execute w]]) = _
  rw [hSelect,hExec]
  by_cases h : r < 10
  · rw [if_pos h,if_pos h,hlk _ 1 (by simp)]
    rfl
  · rw [if_neg h,if_neg h,hlk _ 0 (by simp)]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZSurvivors


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation TriorthogonalCCZ

/-- The literal output of the target injection remains on the two
selected upper gadget endpoints and the final Hadamard endpoint. -/
def targetCCZSurvivorChoice : Fin 3 → CCZUsePacketChoice :=
  ![useGadget 0 1 ((false,false,0),1),useGadget 0 2 ((false,false,0),1),useHadamard 0 3 1]

theorem targetCCZSurvivorChoice_eq (member : Fin 3 → Bool) (r : Fin 3) :
    resolveUsePacket (fun _ => member) (targetCCZSurvivorChoice r) =
      .inr (CCZNodeAuxPacket.useOutput member 0 r) := by
  fin_cases r
  · cases hm : member 1 <;> simp [targetCCZSurvivorChoice,useGadget,resolveUsePacket,CCZPacketChoice.selected,
      CCZNodeAuxPacket.useOutput,CCZNodeAuxPacket.upper,hm]
  · cases hm : member 2 <;> simp [targetCCZSurvivorChoice,useGadget,resolveUsePacket,CCZPacketChoice.selected,
      CCZNodeAuxPacket.useOutput,CCZNodeAuxPacket.upper,hm]
  · simp [targetCCZSurvivorChoice,useHadamard,resolveUsePacket,CCZPacketChoice.selected,CCZPacketChoice.fixed,
      CCZNodeAuxPacket.useOutput]

/-- Locate the exact three surviving packets in original logical output
order. Their keys at this stage are the original preparation keys. -/
theorem targetCCZSurvivorLocations_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
      (member : Fin 3 → Bool) (incoming : Fin 6 → Str),
      f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
        tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]) =
        tup (List.ofFn fun r => R.packet (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r))) := by
  obtain ⟨f,hf,h⟩ := targetCCZReadPacketsFromRoles_polytime targetCCZSurvivorChoice
  refine ⟨f,hf,?_⟩
  intro v base height roster R member incoming
  rw [h R member incoming]
  apply congrArg tup
  apply congrArg List.ofFn
  funext r
  have hRole := targetCCZSurvivorChoice_eq member r
  have he (choice : CCZUsePacketChoice) :
      targetCCZUsePacketRecord R member incoming choice =
        match resolveUsePacket (fun _ => member) choice with
        | .inl r => incoming r
        | .inr p => R.packet (TargetCCZAuxPacket.fromUseAddress p) := by cases choice <;> rfl
  rw [he,hRole]

/-- The accepted completion installs the exact final mask of each
survivor at that survivor's physical address. The caller supplies masks
from the chronological authenticated native checks. -/
theorem targetCCZOutputRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (original : Fin 3 → Str × Str) (keys : Fin 3 → Str),
      f (tup [tup (List.ofFn fun r => tup [(original r).1,(original r).2]),tup (List.ofFn keys)]) =
        tup (List.ofFn fun r => tup [(original r).1,keys r]) := by
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose select hSelect hS using (fun j : Fin 3 => tupField_polytime j)
  let address (r : Fin 3) := field 0 ∘ select r ∘ field 0
  let key (r : Fin 3) := select r ∘ field 1
  let row (r : Fin 3) (w : Str) := tup [address r w,key r w]
  have hRow (r : Fin 3) : PolyTimeComputable (row r) :=
    ((hField 0).comp ((hSelect r).comp (hField 0))).tup2 ((hSelect r).comp (hField 1))
  refine ⟨fun w => tup ((List.ofFn row).map fun f => f w),tuple_polytime (List.ofFn row) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hRow r
  intro original keys
  let packets (r : Fin 3) := tup [(original r).1,(original r).2]
  let w := tup [tup (List.ofFn packets),tup (List.ofFn keys)]
  have hPackets : field 0 w = tup (List.ofFn packets) := hF 0 ![tup (List.ofFn packets),tup (List.ofFn keys)]
  have hKeys : field 1 w = tup (List.ofFn keys) := hF 1 ![tup (List.ofFn packets),tup (List.ofFn keys)]
  have hAt (r : Fin 3) : row r w = tup [(original r).1,keys r] := by
    change tup [field 0 (select r (field 0 w)),select r (field 1 w)] = _
    rw [hPackets,hKeys,hS r packets,hS r keys]
    exact congrArg (fun a => tup [a,keys r]) (hF 0 ![(original r).1,(original r).2])
  change tup ((List.ofFn row).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZCompletion


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode TriorthogonalCCZ

/-- Return the original physical endpoints of the three surviving target
packets with the actual pads in the completed native key state. -/
theorem targetCCZCompleteLivePackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
      (incoming : Fin 6 → Str) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
      (state : NativeCCZKeyState v) (place : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (initialKey : Fin 3 → Str),
      42 ≤ state.controls.length → (∀ entry ∈ state.controls, entry.length ≤ 2) → state.pads.length = ambient →
      let member := state.verifierState.member 0 0
      (∀ r, R.packet (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r)) =
        tup [wireList (List.ofFn fun j => place (r,j)),initialKey r]) →
      let origins (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
      f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
        tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),state.verifierState.code]) =
        tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (state.live place origins r)) := by
  obtain ⟨locations,hLocations,hl⟩ := targetCCZSurvivorLocations_polytime
  obtain ⟨origins,hOrigins,ho⟩ := targetCCZUseKeyOrigins_polytime targetCCZSurvivorChoice
  obtain ⟨members,hMembers,hm⟩ := targetCCZCurrentMembers_polytime
  obtain ⟨addresses,hAddresses,ha⟩ := targetPacketRecordAddresses_polytime
  obtain ⟨keys,hKeys,hk⟩ := nativePlacedCurrentKeys_polytime 3
  obtain ⟨install,hInstall,hI⟩ := targetCCZOutputRecords_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨pads,hPads,hPd⟩ := tupField_polytime (0 : Fin 2)
  let member := members ∘ field 3
  have hMember : PolyTimeComputable member := hMembers.comp (hField 3)
  let originHeader (w : Str) := tup [field 2 (field 0 w),field 1 (field 0 w)]
  have hOriginHeader : PolyTimeComputable originHeader := ((hField 2).comp (hField 0)).tup2 ((hField 1).comp (hField 0))
  let packed (w : Str) := locations (tup [field 0 w,member w,field 1 w])
  have hPacked : PolyTimeComputable packed := by
    apply hLocations.comp
    apply tuple_polytime [field 0,member,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact hMember
  let currentOrigins (w : Str) := origins (tup [originHeader w,member w,field 2 w])
  have hCurrentOrigins : PolyTimeComputable currentOrigins := by
    apply hOrigins.comp
    apply tuple_polytime [originHeader,member,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hOriginHeader
    · exact hMember
    · exact hField _
  let currentRows := addresses ∘ packed
  have hCurrentRows : PolyTimeComputable currentRows := hAddresses.comp hPacked
  let width := field 0 ∘ field 0
  let roster := field 3 ∘ field 0
  let store := pads ∘ field 3
  let args := [width,roster,currentOrigins,currentRows,store]
  let liveKeys (w : Str) := keys (tup (args.map fun f => f w))
  have hLiveKeys : PolyTimeComputable liveKeys := by
    apply hKeys.comp
    apply tuple_polytime args
    intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (hField 0).comp (hField 0)
    · exact (hField 3).comp (hField 0)
    · exact hCurrentOrigins
    · exact hCurrentRows
    · exact hPads.comp (hField 3)
  refine ⟨fun w => install (tup [packed w,liveKeys w]),hInstall.comp (hPacked.tup2 hLiveKeys),?_⟩
  intro v base height ambient original R incoming fallback state place initialKey hLen hDigits hSize publicMember hPlace origin
  let metaFields : Fin 4 → Str := ![unary (3*7^v),unary (4^height),unary base,tup original]
  let a : Fin 4 → Str := ![tup (List.ofFn metaFields),tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),
    state.verifierState.code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hMeta (j : Fin 4) : field j (field 0 w) = metaFields j := (congrArg (field j) (hA 0)).trans (hF j metaFields)
  have hMember' : member w = tup (List.ofFn fun g => unary (publicMember g).toNat) :=
    (congrArg members (hA 3)).trans (hm state.verifierState hLen hDigits)
  let row (r : Fin 3) := (wireList (List.ofFn fun j => place (r,j)),initialKey r)
  have hPacked' : packed w = tup (List.ofFn fun r => tup [(row r).1,(row r).2]) := by
    change locations (tup [field 0 w,member w,field 1 w]) = _
    rw [hA 0,hMember',hA 1]
    have hAt := hl R publicMember incoming
    change locations (tup [a 0,tup (List.ofFn fun g => unary (publicMember g).toNat),a 1]) = _ at hAt
    rw [hAt]
    simp only [hPlace,row]
  have hRows' : currentRows w = packetRows place := by
    change addresses (packed w) = _
    rw [hPacked']
    simpa only [row,List.map_ofFn,Function.comp_def,packetRows] using ha (List.ofFn row)
  have hOrigins' : currentOrigins w = tup (List.ofFn fun r => (origin r).code) := by
    change origins (tup [tup [field 2 (field 0 w),field 1 (field 0 w)],member w,field 2 w]) = _
    rw [hMeta,hMeta,hMember',hA 2]
    exact ho R fallback publicMember
  have hPads' : store w = tup state.verifierState.pads := (congrArg pads (hA 3)).trans
    (hPd ![tup state.verifierState.pads,tup state.verifierState.controls])
  have hLiveKeys' : liveKeys w = nativePacketKeys (state.live place origin) := by
    change keys (tup [field 0 (field 0 w),field 3 (field 0 w),currentOrigins w,currentRows w,store w]) = _
    rw [hMeta,hMeta,hOrigins',hRows',hPads']
    have hOutput := hk origin place state.verifierState.pads (by simpa [NativeCCZKeyState.verifierState] using hSize)
    exact hOutput.trans (state.liveKeys_code place origin)
  change install (tup [packed w,liveKeys w]) = _
  rw [hPacked',hLiveKeys',nativePacketKeys,hI row (fun r => nativePacketKey (state.live place origin r))]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZLivePackets


set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout

/-- Read the three current Section 11 packets in compiled operand order
and pass the completed Section 10 resource state through unchanged. -/
theorem targetCCZLivePackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (compiledTargetWord lam C).length)
      (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C))) (live : List Str)
      (retained : Str) (hLive : ∀ r, (operands r).val < live.length),
      (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2) →
      f (tup [commonInput lam C,unary i.val,tup live,retained]) =
        tup [wireList (List.ofFn operands),unary (targetInstructionRosterBase lam C i.val),
          tup (List.ofFn fun r => live[(operands r).val]'(hLive r)),retained] := by
  obtain ⟨operands,hOperands,hs⟩ := targetInstructionOperands_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose select hSelect hS using (fun j : Fin 2 => tupField_polytime j)
  choose wire hWire hW using (fun j : Fin 3 => tupField_polytime j)
  let schedule (w : Str) := operands (tup [field 0 w,field 1 w])
  have hSchedule : PolyTimeComputable schedule := hOperands.comp ((hField 0).tup2 (hField 1))
  let wires := select 0 ∘ schedule
  let index := select 1 ∘ schedule
  have hWires : PolyTimeComputable wires := (hSelect 0).comp hSchedule
  have hIndex : PolyTimeComputable index := (hSelect 1).comp hSchedule
  let packet (r : Fin 3) (w : Str) := lookup (tup [wire r (wires w),field 2 w])
  have hPacket (r : Fin 3) : PolyTimeComputable (packet r) :=
    hLookup.comp (((hWire r).comp hWires).tup2 (hField 2))
  let bank (w : Str) := tup ((List.ofFn packet).map fun f => f w)
  have hBank : PolyTimeComputable bank := by
    apply tuple_polytime (List.ofFn packet)
    intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hPacket r
  let fs := [wires,index,bank,field 3]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hWires
    · exact hIndex
    · exact hBank
    · exact hField 3
  intro lam C i ops live retained hLive hGate
  let a : Fin 4 → Str := ![commonInput lam C,unary i.val,tup live,retained]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  let operandWord := wireList (List.ofFn ops)
  let address := unary (targetInstructionRosterBase lam C i.val)
  have hSchedule' : schedule w = tup [operandWord,address] := by
    change operands (tup [field 0 w,field 1 w]) = _
    rw [hA,hA]
    change operands (tup [commonInput lam C,unary i.val]) = _
    rw [hs lam C i,hGate]
    rfl
  have hWires' : wires w = operandWord := (congrArg (select 0) hSchedule').trans (hS 0 ![operandWord,address])
  have hIndex' : index w = address := (congrArg (select 1) hSchedule').trans (hS 1 ![operandWord,address])
  have hAt (r : Fin 3) : packet r w = live[(ops r).val]'(hLive r) := by
    have hWord : operandWord = tup (List.ofFn fun j => unary (ops j).val) := by
      simp only [operandWord,wireList,List.map_ofFn,Function.comp_def]
    change lookup (tup [wire r (wires w),field 2 w]) = _
    rw [hWires',hWord,hW,show field 2 w = tup live from hA 2,hl _ _ (hLive r)]
  have hBank' : bank w = tup (List.ofFn fun r => live[(ops r).val]'(hLive r)) := by
    simp only [bank,List.map_ofFn,Function.comp_def,hAt]
  change tup [wires w,index w,bank w,field 3 w] = _
  rw [hWires',hIndex',hBank',hA 3]
  rfl

/-- Install the completed CCZ output packets in their logical wire slots.
The entire record changes, including its physical address. -/
def targetCCZLiveUpdate {n : ℕ} (operands : Fin 3 → Fin n) (outputs : Fin 3 → Str) (live : List Str) : List Str :=
  nativePadStoreWrite (fun r => (operands r).val) outputs live

/-- Accept the same operand word emitted by `targetCCZLivePackets_polytime`
and install all three output records from the completed gate. -/
theorem targetCCZLiveUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n : ℕ} (operands : Fin 3 → Fin n) (outputs : Fin 3 → Str) (live : List Str),
      (∀ r, (operands r).val < live.length) →
      f (tup [wireList (List.ofFn operands),tup (List.ofFn outputs),tup live]) =
        tup (targetCCZLiveUpdate operands outputs live) := by
  obtain ⟨f,hf,h⟩ := nativePadStoreWrite_polytime 3
  refine ⟨f,hf,?_⟩
  intro n operands outputs live hi
  simpa only [wireList,List.map_ofFn,Function.comp_def,targetCCZLiveUpdate] using h (fun r => (operands r).val) outputs live hi

/-- An unaffected logical wire keeps the same live record. -/
theorem targetCCZLiveUpdate_retains {n : ℕ} (operands : Fin 3 → Fin n) (outputs : Fin 3 → Str)
    (live : List Str) (i : ℕ) (hi : i < live.length) (hMiss : ∀ r, (operands r).val ≠ i) :
    ∃ h : i < (targetCCZLiveUpdate operands outputs live).length,
      (targetCCZLiveUpdate operands outputs live)[i]'h = live[i] :=
  ⟨_,nativePadStoreWrite_retains _ _ _ _ hi hMiss⟩

/-- An updated logical wire reads the matching output packet, using the
actual operand order of the gate. -/
theorem targetCCZLiveUpdate_read {n : ℕ} (operands : Fin 3 → Fin n) (outputs : Fin 3 → Str)
    (live : List Str) (hDistinct : Function.Injective operands) (r : Fin 3) (hr : (operands r).val < live.length) :
    ∃ h : (operands r).val < (targetCCZLiveUpdate operands outputs live).length,
      (targetCCZLiveUpdate operands outputs live)[(operands r).val]'h = outputs r :=
  ⟨_,nativePadStoreWrite_read _ (fun _ _ h => hDistinct (Fin.ext h)) _ _ r hr⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZTypedReplay


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ TrapCode

/-- The six current inputs and this target invocation's original fresh
packets share one disjoint physical placement. Record order is part of
the placement contract. -/
structure TargetCCZInjectionGeometry {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (incoming : Fin 6 → Str) (ambient : ℕ) where
  place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient
  initialKey : Fin 6 ⊕ TargetCCZAuxPacket → Str
  recordAt (p : Fin 6 ⊕ TargetCCZAuxPacket) : Sum.elim incoming R.packet p =
    tup [wireList (List.ofFn fun j => place (p,j)),initialKey p]

theorem targetCCZUsePacketRecord_cases {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (member : Fin 3 → Bool) (incoming : Fin 6 → Str)
    (p : CCZUsePacketChoice) : targetCCZUsePacketRecord R member incoming p =
      Sum.elim incoming R.packet
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) p)) := by
  cases p <;> rfl

/-- The exact physical native check context for one chronological target
injection cut. The arity transport keeps the declared wire order. -/
def targetCCZPlacedUse {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool) (s : Fin 10) :
    NativeCCZPlacedUse v (cczUseReadRoleCount s) (cczUseWriteRoleCount s) ambient roster :=
  let h := cczUseWriteRoleCount_eq tracks 0 s
  ⟨targetCCZReadPlacement split tracks member s G.place,
    (((finCongr h.symm).toEmbedding).prodMap (Function.Embedding.refl _)).trans (targetCCZWritePlacement tracks member s G.place),
    fun r => targetCCZUseKeyOrigin R fallback member (cczUseReadRole split tracks 0 s r),
    fun r => targetCCZUseKeyOrigin R fallback member (cczUseUpdateChoices tracks 0 s)[Fin.cast h.symm r]⟩

private theorem cvqcPrivate6_targetCCZPlacedUse_code {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool) (s : Fin 10) :
    (targetCCZPlacedUse G fallback split tracks member s).code =
      cczPlacedKeyContext (targetCCZReadPlacement split tracks member s G.place)
        (fun r => targetCCZUseKeyOrigin R fallback member (cczUseReadRole split tracks 0 s r))
        (targetCCZWritePlacement tracks member s G.place)
        (fun r => targetCCZUseKeyOrigin R fallback member (cczUseUpdateChoices tracks 0 s)[r]) := by
  let write := targetCCZWritePlacement tracks member s G.place
  let origin (r : Fin (cczUseUpdateChoices tracks 0 s).length) :=
    (targetCCZUseKeyOrigin R fallback member (cczUseUpdateChoices tracks 0 s)[r]).code
  let row (r : Fin (cczUseUpdateChoices tracks 0 s).length) := wireList (List.ofFn fun j => write (r,j))
  let h := cczUseWriteRoleCount_eq tracks 0 s
  have hRow : (List.ofFn fun r : Fin (cczUseWriteRoleCount s) => row (Fin.cast h.symm r)) = List.ofFn row :=
    (List.ofFn_congr h row).symm
  have hKey : (List.ofFn fun r : Fin (cczUseWriteRoleCount s) => origin (Fin.cast h.symm r)) = List.ofFn origin :=
    (List.ofFn_congr h origin).symm
  change tup [_,_,tup (List.ofFn fun r => row (Fin.cast h.symm r)),tup (List.ofFn fun r => origin (Fin.cast h.symm r))] =
    tup [_,_,tup (List.ofFn row),tup (List.ofFn origin)]
  rw [hRow,hKey]
  rfl

/-- The ten target cuts use the same typed, prelude-aware feedback
transition as the native distillation tree. Out-of-range cuts reject. -/
noncomputable def targetCCZNativeAdvance {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (r : ℕ) (raw : Str) (state : NativeCCZKeyState v) : Option (NativeCCZKeyState v) :=
  if h : r < 10 then
    let s : Fin 10 := ⟨r,h⟩
    let g := targetCCZControlOrdinal s
    let member := state.verifierState.member 0 0
    nativeCCZUseAdvance split tracks π state raw (state.verifierState.privateControl 0 0 g) (order g) g.val s
      (targetCCZPlacedUse G fallback split tracks member s)
  else none

/-- Exact Section 11 feedback machine on a chronological clipped reply.
It applies the shared ten-stage authenticated transition to the actual
physical read and write roles of this target invocation. -/
theorem targetCCZTypedReplayMachine_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
        (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
        (r : ℕ) (raw : Str) (state : NativeCCZKeyState v),
        42 ≤ state.controls.length → (∀ entry ∈ state.controls, entry.length ≤ 2) → state.pads.length = ambient →
        let context := targetCCZReplayRequestContext (tup [unary (3*7^v),unary (4^height),unary base,tup roster])
          (tup (List.ofFn incoming)) (tup (List.ofFn fun g => (fallback g).code)) (unary (7^v))
          (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
        f (tup [verifierReplayRecord context r raw,state.verifierState.code]) =
          encOpt ((targetCCZNativeAdvance G fallback split tracks π order r raw state).map
            (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨request,hRequest,hR⟩ := targetCCZReplyRequest_polytime split tracks
  obtain ⟨machine,hMachine,hM⟩ := nativeCCZUseStageReplay_polytime split tracks
  obtain ⟨f,hf,hF⟩ := targetCCZReplayRequest_polytime hRequest hMachine
  refine ⟨f,hf,?_⟩
  intro v base height ambient roster R incoming G fallback π order r raw state hCount hDigits hFit context
  rw [show f (tup [verifierReplayRecord context r raw,state.verifierState.code]) = _ from hF _ _ _ _ _ _ r raw _]
  by_cases hr : r < 10
  · rw [if_pos hr]
    let s : Fin 10 := ⟨r,hr⟩
    let g := targetCCZControlOrdinal s
    let member := state.verifierState.member 0 0
    let read := targetCCZReadPlacement split tracks member s G.place
    let write := targetCCZWritePlacement tracks member s G.place
    let P := targetCCZPlacedUse G fallback split tracks member s
    have hRead (t : Fin (cczUseReadRoleCount s)) : targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s t) =
        tup [wireList (List.ofFn fun j => read (t,j)),G.initialKey (targetCCZReadAddress split tracks member s t)] := by
      rw [targetCCZUsePacketRecord_cases]
      exact G.recordAt _
    have hWrite (t : Fin (cczUseUpdateChoices tracks 0 s).length) : targetCCZUsePacketRecord R member incoming (cczUseUpdateChoices tracks 0 s)[t] =
        tup [wireList (List.ofFn fun j => write (t,j)),G.initialKey (targetCCZWriteAddress tracks member s t)] := by
      rw [targetCCZUsePacketRecord_cases]
      exact G.recordAt _
    have hRequest' := hR s R state.verifierState incoming fallback π raw order read write
      (fun t => G.initialKey (targetCCZReadAddress split tracks member s t))
      (fun t => G.initialKey (targetCCZWriteAddress tracks member s t)) hCount hDigits hRead hWrite
    change request (tup [unary s.val,tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
      tup (List.ofFn incoming),tup (List.ofFn fun t => (fallback t).code),unary (7^v),
      wireList (List.ofFn (flatTrapPermutation π)),raw,tup (List.ofFn fun t => [order t]),state.verifierState.code]]) = _ at hRequest'
    rw [hRequest']
    change machine (tup [unary s.val,tup [tup [unary (3*7^v),tup roster,_,_,unary g.val],state.verifierState.code]]) = _
    rw [← cvqcPrivate6_targetCCZPlacedUse_code G fallback split tracks member s]
    change machine (tup [unary s.val,tup [P.payload (cczUseReplyContext π raw (state.verifierState.privateControl 0 0 g) (order g)) g.val,
      state.verifierState.code]]) = _
    rw [hM s P π state raw _ _ _ hFit (by have := g.isLt; omega)]
    unfold targetCCZNativeAdvance
    rw [dif_pos hr]
  · rw [if_neg hr]
    simp [targetCCZNativeAdvance,hr,encOpt]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetNativeCommands


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open TriorthogonalCCZ NativeProgramEncoding RealCompilerLayout

noncomputable section

/-- The aligned physical rows of a selected leaf retain both their block
order and their within-block order from the accepted preparation. -/
def preparationLeafPacket {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (leaf : Fin L.selected.length) (row : Fin k.logicalWires) : Fin (3*7^v) ↪ Fin ambient :=
  (⟨fun i => finProdFinEquiv (row,i),fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩ :
    Fin (3*7^v) ↪ Fin (k.resourceRows v)).trans (L.wire leaf)

theorem preparationLeafPacket_disjoint {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (leaf : Fin L.selected.length) (r s : Fin k.logicalWires) (h : r ≠ s) (i j : Fin (3*7^v)) :
    preparationLeafPacket L leaf r i ≠ preparationLeafPacket L leaf s j := by
  intro he
  exact h (congrArg Prod.fst (finProdFinEquiv.injective ((L.wire leaf).injective he)))

/-- The actual serialized rows of the leaf record select the same physical
packet as the typed preparation placement. -/
theorem preparationLeafPacket_code {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (leaf : Fin L.selected.length) (row : Fin k.logicalWires) :
    let n := 3*7^v
    let wires := List.ofFn (fun i : Fin (k.resourceRows v) => unary (L.wire leaf i).val)
    tup ((wires.drop (row.val*n)).take n) = wireList (List.ofFn (preparationLeafPacket L leaf row)) := by
  intro n wires
  change tup ((wires.drop (row.val*n)).take n) =
    tup ((List.ofFn (preparationLeafPacket L leaf row)).map fun i => unary i.val)
  apply congrArg tup
  have hFit : row.val*n+n ≤ k.resourceRows v := by
    change row.val*n+n ≤ k.logicalWires*n
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n row.isLt
  have hLength : (wires.drop (row.val*n)).length ≥ n := by
    simp only [wires,List.length_drop,List.length_ofFn]
    omega
  apply List.ext_getElem
  · rw [List.length_take,Nat.min_eq_left hLength,List.length_map,List.length_ofFn]
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_ofFn]
    simp only [List.getElem_ofFn,preparationLeafPacket,Function.Embedding.trans_apply]
    congr 2
    apply Fin.ext
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rfl

/-- A Bell read uses the live data as control and the first H-resource
endpoint as target, each in its original within-block order. -/
def targetHadamardBellPlacement {n ambient : ℕ} (live resource : Fin n ↪ Fin ambient)
    (h : ∀ i j, live i ≠ resource j) : Fin 2 × Fin n ↪ Fin ambient where
  toFun q := if q.1 = 0 then live q.2 else resource q.2
  inj' := by
    intro a b hab
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    fin_cases i <;> fin_cases j
    · exact Prod.ext rfl (live.injective hab)
    · exact (h u v hab).elim
    · exact (h v u hab.symm).elim
    · exact Prod.ext rfl (resource.injective hab)

@[simp] theorem targetHadamardBellPlacement_live {n ambient : ℕ} (live resource : Fin n ↪ Fin ambient)
    (h : ∀ i j, live i ≠ resource j) (i : Fin n) : targetHadamardBellPlacement live resource h (0,i) = live i := rfl

@[simp] theorem targetHadamardBellPlacement_resource {n ambient : ℕ} (live resource : Fin n ↪ Fin ambient)
    (h : ∀ i j, live i ≠ resource j) (i : Fin n) : targetHadamardBellPlacement live resource h (1,i) = resource i := rfl

/-- Compile the public Bell command for the literal compiled H instruction.
The verifier receives the second endpoint address and keeps it at the same
logical wire ordinal in its live packet table. -/
theorem targetHadamardCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} lam C (i : Fin (compiledTargetWord lam C).length)
      (wire : Fin (ambientWidth C.n (targetTicketBits lam C))) (place : Fin 2 × Fin n ↪ Fin ambient)
      (gates reports : ℕ) (roster liveRows wires : List Str) (keys : Str) (tail : List Str)
      (hLive : wire.val < liveRows.length) (hJob : targetInstructionRosterBase lam C i.val < roster.length),
      (compiledTargetWord lam C)[i] = .h wire →
      liveRows[wire.val] = wireList (List.ofFn fun j : Fin n => place (0,j)) →
      roster[targetInstructionRosterBase lam C i.val] = tup (tup [tup wires,keys] :: tail) →
      2*n ≤ wires.length → tup (wires.take n) = wireList (List.ofFn fun j : Fin n => place (1,j)) →
      2*n ≤ gates → 2*n ≤ reports →
      f (tup [commonInput lam C,unary i.val,unary ambient,unary gates,unary reports,unary n,tup roster,tup liveRows]) =
        tup [evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl,
          tup ((wires.drop n).take n)] := by
  obtain ⟨schedule,hSchedule,hs⟩ := targetHadamardSchedule_polytime
  obtain ⟨command,hCommand,hc⟩ := targetHadamardReadProgram_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let select (w : Str) := schedule (tup [field 0 w,field 1 w])
  have hSelect : PolyTimeComputable select := hSchedule.comp ((hField 0).tup2 (hField 1))
  let wire := pair 0 ∘ select
  let job := pair 1 ∘ select
  have hWire : PolyTimeComputable wire := (hPair 0).comp hSelect
  have hJob : PolyTimeComputable job := (hPair 1).comp hSelect
  let live (w : Str) := lookup (tup [wire w,field 7 w])
  have hLive : PolyTimeComputable live := hLookup.comp (hWire.tup2 (hField 7))
  let fs := [field 2,field 3,field 4,field 5,job,field 6,live]
  refine ⟨fun w => command (tup (fs.map fun fn => fn w)),hCommand.comp (tuple_polytime fs ?_),?_⟩
  · intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hJob | exact hLive
  intro n ambient lam C i q place gates reports roster liveRows wires keys tail hLiveAt hJobAt hInstruction
    hData hRoster hFit hResource hGates hReports
  let a : Fin 8 → Str := ![commonInput lam C,unary i.val,unary ambient,unary gates,unary reports,unary n,
    tup roster,tup liveRows]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  let ordinal := targetInstructionRosterBase lam C i.val
  have hSelect' : select w = tup [unary q.val,unary ordinal] := by
    change schedule (tup [field 0 w,field 1 w]) = _
    rw [hA 0,hA 1]
    exact hs lam C i q hInstruction
  have hWire' : wire w = unary q.val := (congrArg (pair 0) hSelect').trans (hP 0 ![unary q.val,unary ordinal])
  have hJob' : job w = unary ordinal := (congrArg (pair 1) hSelect').trans (hP 1 ![unary q.val,unary ordinal])
  have hLive' : live w = wireList (List.ofFn fun j : Fin n => place (0,j)) := by
    change lookup (tup [wire w,field 7 w]) = _
    rw [hWire',show field 7 w = tup liveRows from hA 7,hl _ _ hLiveAt,hData]
  change command (tup [field 2 w,field 3 w,field 4 w,field 5 w,job w,field 6 w,live w]) = _
  rw [hA 2,hA 3,hA 4,hA 5,hJob',hA 6,hLive']
  exact hc place gates reports roster wires keys tail ordinal hJobAt hRoster hFit hResource hGates hReports

/-- Compile one final logical Z measurement in the exact original output
order, using the surviving packet in the verifier's live wire table. -/
theorem targetTerminalCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} lam C (i : Fin (targetTerminalWires lam C).length)
      (place : Fin 1 × Fin n ↪ Fin ambient) (gates reports : ℕ) (liveRows : List Str)
      (hLive : ((targetTerminalWires lam C)[i]).val < liveRows.length),
      liveRows[((targetTerminalWires lam C)[i]).val] = wireList (List.ofFn fun j : Fin n => place (0,j)) →
      n ≤ reports →
      f (tup [commonInput lam C,unary i.val,unary ambient,unary gates,unary reports,unary n,tup liveRows]) =
        evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl := by
  obtain ⟨outputs,hOutputs,ho⟩ := targetTerminalWires_polytime
  obtain ⟨compile,hCompile,hc⟩ := targetTerminalReadProgram_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let wire (w : Str) := lookup (tup [field 1 w,outputs (field 0 w)])
  have hWire : PolyTimeComputable wire := hLookup.comp ((hField 1).tup2 (hOutputs.comp (hField 0)))
  let live (w : Str) := lookup (tup [wire w,field 6 w])
  have hLive : PolyTimeComputable live := hLookup.comp (hWire.tup2 (hField 6))
  let fs := [field 2,field 3,field 4,field 5,live]
  refine ⟨fun w => compile (tup (fs.map fun fn => fn w)),hCompile.comp (tuple_polytime fs ?_),?_⟩
  · intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hLive
  intro n ambient lam C i place gates reports liveRows hLiveAt hData hReports
  let a : Fin 7 → Str := ![commonInput lam C,unary i.val,unary ambient,unary gates,unary reports,unary n,tup liveRows]
  let w := tup (List.ofFn a)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hWire' : wire w = unary ((targetTerminalWires lam C)[i]).val := by
    change lookup (tup [field 1 w,outputs (field 0 w)]) = _
    rw [show field 1 w = unary i.val from hA 1,show field 0 w = commonInput lam C from hA 0,ho]
    change lookup (tup [unary i.val,tup ((targetTerminalWires lam C).map fun j => unary j.val)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
    rfl
  have hLive' : live w = wireList (List.ofFn fun j : Fin n => place (0,j)) := by
    change lookup (tup [wire w,field 6 w]) = _
    rw [hWire',show field 6 w = tup liveRows from hA 6,hl _ _ hLiveAt,hData]
  change compile (tup [field 2 w,field 3 w,field 4 w,field 5 w,live w]) = _
  rw [hA 2,hA 3,hA 4,hA 5,hLive']
  exact hc place gates reports hReports

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedAuxiliary


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity Distillation TriorthogonalCCZ TrapCode

/-- Recover the actual first selected leaf coordinates and masked root
key for each of a target CCZ's fresh jobs. The raw roster record is the
one emitted by preparation and carries the actual terminal key bytes. -/
theorem targetCCZAuxiliary_fromLeaves {v base ambient sourceRounds height jobBase : ℕ} {plans : List MBQCCopyPlan}
    (L : (p : TargetCCZAuxPacket) → PreparationLeafPlacement p.kind v base ambient sourceRounds plans)
    (keys roster : List Str) (hFit : ∀ p, 4^height ≤ (L p).selected.length)
    (hKeyRows : ∀ p (j : Fin (L p).selected.length), mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      ((L p).copyIndex j).val 0+p.kind.resourceRows v ≤ keys.length)
    (hDigits : ∀ w ∈ keys, w.length ≤ 2)
    (hJob : ∀ p, roster[jobBase+p.jobOffset]? = some (distillationKeyRecords ((L p).distillationBank keys))) :
    ∃ R : TargetCCZAuxiliaryBank v jobBase height roster,
      ∀ (p : TargetCCZAuxPacket) (hLeaf : 0 < (L p).selected.length),
        R.packet p = targetLivePacket (preparationLeafPacket (L p) ⟨0,hLeaf⟩ p.row)
          (nativePreparedPacketKeys p.kind v ((L p).distillationBank keys) 0 height p.row) := by
  let head (p : TargetCCZAuxPacket) : Fin (L p).selected.length := ⟨0,(by positivity : 0 < 4^height).trans_le (hFit p)⟩
  let wires (p : TargetCCZAuxPacket) := List.ofFn fun r : Fin (p.kind.resourceRows v) => unary ((L p).wire (head p) r).val
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let firstKey (p : TargetCCZAuxPacket) := mbqcTerminalKeyIndex copies ((L p).copyIndex (head p)).val 0
  let digits (p : TargetCCZAuxPacket) := (keys.drop (firstKey p)).take (p.kind.resourceRows v)
  let tail (p : TargetCCZAuxPacket) := ((L p).distillationBank keys).drop 1
  have hBank (p : TargetCCZAuxPacket) : (L p).distillationBank keys = (tup (wires p),digits p) :: tail p := by
    have hPos : 0 < ((L p).distillationBank keys).length := by
      rw [(L p).distillationBank_length]
      exact (head p).isLt
    have hCons := List.drop_eq_getElem_cons hPos
    rw [List.drop_zero] at hCons
    have hHead : ((L p).distillationBank keys)[0] = (tup (wires p),digits p) := by
      simp only [PreparationLeafPlacement.distillationBank,List.getElem_ofFn]
      change (wireList (List.ofFn fun r => (L p).placement (head p,r)),digits p) = (tup (wires p),digits p)
      simp only [wireList,List.map_ofFn,Function.comp_def]
      rfl
    exact hCons.trans (congrArg (fun h => h :: tail p) hHead)
  have hJobFit (p : TargetCCZAuxPacket) : jobBase+p.jobOffset < roster.length :=
    (List.getElem?_eq_some_iff.mp (hJob p)).choose
  have hWidth (p : TargetCCZAuxPacket) : p.row.val*(3*7^v)+(3*7^v) ≤ (wires p).length := by
    rw [List.length_ofFn,← Nat.succ_mul]
    exact Nat.mul_le_mul_right (3*7^v) p.row.isLt
  let R : TargetCCZAuxiliaryBank v jobBase height roster :=
    { wires := wires
      rootDigits := digits
      tail := tail
      jobFits := hJobFit
      original := fun p => (List.getElem?_eq_some_iff.mp (hJob p)).choose_spec.trans (congrArg distillationKeyRecords (hBank p))
      wireFits := hWidth
      bankFits := fun p => by
        rw [← hBank p,(L p).distillationBank_length]
        exact hFit p
      rowFits := fun p => by
        rw [← hBank p]
        exact (L p).distillationBank_enough keys (hKeyRows p)
      digitFits := fun p => by
        rw [← hBank p]
        exact (L p).distillationBank_digits keys hDigits }
  refine ⟨R,?_⟩
  intro p hLeaf
  change tup [tup (((wires p).drop (p.row.val*(3*7^v))).take (3*7^v)),
    nativePacketKey (nativePreparedPacketKeys p.kind v ((tup (wires p),digits p) :: tail p) 0 height p.row)] = _
  rw [← hBank p,show tup (((wires p).drop (p.row.val*(3*7^v))).take (3*7^v)) =
    wireList (List.ofFn (preparationLeafPacket (L p) ⟨0,hLeaf⟩ p.row)) from preparationLeafPacket_code (L p) (head p) p.row]
  rfl

private theorem cvqcPrivate8_targetCCZAuxJob_bound (p : TargetCCZAuxPacket) : p.jobOffset < cczEvaluationJobs.length :=
  (List.getElem?_eq_some_iff.mp p.rosterKind).choose

/-- Address the actual target use auxiliary in the accepted global roster,
before the CCZ tree's node-local auxiliary jobs. -/
def targetCCZGlobalUseAuxJob (depth : ℕ) (before after : List PreparationTreeKind) (p : TargetCCZAuxPacket) :
    Fin (cczGlobalJobs depth before after).length :=
  ⟨before.length+p.jobOffset,by
    simp only [cczGlobalJobs,gatePreparationJobs,List.length_append]
    have := cvqcPrivate8_targetCCZAuxJob_bound p
    omega⟩

theorem targetCCZGlobalUseAuxJob_kind (depth : ℕ) (before after : List PreparationTreeKind) (p : TargetCCZAuxPacket) :
    (cczGlobalJobs depth before after)[targetCCZGlobalUseAuxJob depth before after p] = p.kind := by
  have h : (cczGlobalJobs depth before after)[(targetCCZGlobalUseAuxJob depth before after p).val]? = some p.kind := by
    simp only [cczGlobalJobs,targetCCZGlobalUseAuxJob,gatePreparationJobs,List.append_assoc]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (cvqcPrivate8_targetCCZAuxJob_bound p)]
    exact p.rosterKind
  rw [List.getElem?_eq_getElem (targetCCZGlobalUseAuxJob depth before after p).isLt,Option.some.injEq] at h
  exact h

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem cvqcPrivate8_transportedLeaf_selected {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k')
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans) :
    (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans).selected = L.selected := by
  cases h
  rfl

private theorem cvqcPrivate8_transportedLeaf_bank {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k') (keys : List Str)
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans) :
    (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans).distillationBank keys =
      L.distillationBank keys := by
  cases h
  rfl

private theorem cvqcPrivate8_transportedLeaf_keyWidth {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k') (keys : List Str)
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (hWidth : ∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+k.resourceRows v ≤ keys.length) :
    let R : PreparationLeafPlacement k' v base ambient sourceRounds plans := h ▸ L
    ∀ j : Fin R.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (R.copyIndex j).val 0+k'.resourceRows v ≤ keys.length := by
  cases h
  exact hWidth

/-- The original selected preparation geometry of a target auxiliary. -/
noncomputable def targetUseLeaf (p : TargetCCZAuxPacket) :
    PreparationLeafPlacement p.kind v P.base ambient P.sourceRounds P.plans :=
  let job := targetCCZGlobalUseAuxJob depth before after p
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  targetCCZGlobalUseAuxJob_kind depth before after p ▸ L

theorem targetUseLeaf_nonempty (p : TargetCCZAuxPacket) : 0 < (P.targetUseLeaf p).selected.length := by
  let jobs := cczGlobalJobs depth before after
  let job := targetCCZGlobalUseAuxJob depth before after p
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hCount : L.selected.length = jobs[job].realCopies depth :=
    preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hK := targetCCZGlobalUseAuxJob_kind depth before after p
  have hTransport : (P.targetUseLeaf p).selected = L.selected := cvqcPrivate8_transportedLeaf_selected hK L
  rw [hTransport,hCount,show jobs[job] = p.kind from hK]
  cases p <;> simp only [TargetCCZAuxPacket.kind,PreparationTreeKind.realCopies,PreparationTreeKind.arity] <;> positivity

/-- The fourteen-job target region supplies the exact original auxiliary
records, before any target feedback modifies their physical pads. -/
theorem targetAuxiliaryBank_exists (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) :
    ∃ R : TargetCCZAuxiliaryBank v before.length depth P.roster,
      ∀ (p : TargetCCZAuxPacket) (hLeaf : 0 < (P.targetUseLeaf p).selected.length),
        R.packet p = targetLivePacket (preparationLeafPacket (P.targetUseLeaf p) ⟨0,hLeaf⟩ p.row)
          (nativePreparedPacketKeys p.kind v ((P.targetUseLeaf p).distillationBank P.keys) 0 depth p.row) := by
  let jobs := cczGlobalJobs depth before after
  let job := targetCCZGlobalUseAuxJob depth before after
  let L (p : TargetCCZAuxPacket) := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit (job p)
  have hFit (p : TargetCCZAuxPacket) : 4^depth ≤ (P.targetUseLeaf p).selected.length := by
    have hK := targetCCZGlobalUseAuxJob_kind depth before after p
    have hCount : (L p).selected.length = jobs[job p].realCopies depth :=
      preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
        P.tapes P.keys P.tapes_length P.dataFits P.keysFit (job p)
    have hNot : p.kind ≠ .ccz := by cases p <;> simp [TargetCCZAuxPacket.kind]
    have hC : (P.targetUseLeaf p).selected.length = (L p).selected.length := by
      exact congrArg List.length (cvqcPrivate8_transportedLeaf_selected hK (L p))
    rw [hC,hCount,show jobs[job p] = p.kind from hK,PreparationTreeKind.realCopies_of_four _ _ hNot]
  have hKeys (p : TargetCCZAuxPacket) (j : Fin (P.targetUseLeaf p).selected.length) :
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 P.sourceRounds P.plans) ((P.targetUseLeaf p).copyIndex j).val 0+
        p.kind.resourceRows v ≤ P.keys.length := by
    have hWidth := preparationRosterLeafPlacement_keyWidth v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit (job p)
    have hK := targetCCZGlobalUseAuxJob_kind depth before after p
    exact cvqcPrivate8_transportedLeaf_keyWidth hK P.keys (L p) hWidth j
  have hJob (p : TargetCCZAuxPacket) : P.roster[before.length+p.jobOffset]? =
      some (distillationKeyRecords ((P.targetUseLeaf p).distillationBank P.keys)) := by
    have hp := preparationRosterLeafPlacement_at v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit (job p)
    have hAt : P.roster[before.length+p.jobOffset]? = some (distillationKeyRecords ((L p).distillationBank P.keys)) := by
      exact hp.trans (congrArg some ((L p).distillationBank_encode P.keys).symm)
    rw [hAt]
    have hK := targetCCZGlobalUseAuxJob_kind depth before after p
    exact congrArg some (congrArg distillationKeyRecords (cvqcPrivate8_transportedLeaf_bank hK P.keys (L p)).symm)
  exact targetCCZAuxiliary_fromLeaves P.targetUseLeaf P.keys P.roster hFit hKeys hDigits hJob

end TriorthogonalCCZ.CCZGlobalPreparationLayout

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZAdvance


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

private theorem cvqcPrivate9_targetCCZSurvivor_roundtrip (member : Fin 3 → Bool) (r : Fin 3) :
    (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r)).toUseAddress =
      CCZNodeAuxPacket.useOutput member 0 r := by
  have hPath (p : TargetCCZAuxPacket) : (TargetCCZAuxPacket.fromUseAddress p.toUseAddress).toUseAddress = p.toUseAddress :=
    congrArg TargetCCZAuxPacket.toUseAddress (TargetCCZAuxPacket.fromUseAddress_toUseAddress p)
  fin_cases r
  · exact hPath (.gadget 1 ((member 1,false,false,0),1))
  · exact hPath (.gadget 2 ((member 2,false,false,0),1))
  · exact hPath (.hadamard 3 1)

/-- A target CCZ retains the output endpoints of the literal native use
word and maps them back to the three original operand slots. -/
def targetCCZSurvivorAddress (member : Fin 3 → Bool) : Fin 3 ↪ (Fin 6 ⊕ TargetCCZAuxPacket) where
  toFun r := .inr (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r))
  inj' := by
    intro r s h
    have he := congrArg TargetCCZAuxPacket.toUseAddress (Sum.inr.inj h)
    rw [cvqcPrivate9_targetCCZSurvivor_roundtrip,cvqcPrivate9_targetCCZSurvivor_roundtrip] at he
    have hPair := CCZNodeAuxPacket.useOutput_injective (fun _ => member)
      (a₁ := (r,0)) (a₂ := (s,0)) he
    exact congrArg Prod.fst hPair

def targetCCZSurvivorPlacement {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (member : Fin 3 → Bool) :
    Fin 3 × Fin (3*7^v) ↪ Fin ambient :=
  ((targetCCZSurvivorAddress member).prodMap (Function.Embedding.refl _)).trans G.place

/-- Successful completion installs exactly the three final typed pads at
surviving physical endpoints. A failed native read leaves the outer
target replay rejected. -/
theorem targetCCZFinishGate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base height ambient n : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
      (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
      (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (state : Option (NativeCCZKeyState v))
      (operands : Fin 3 → Fin n) (live : List Str) (_hLive : ∀ r, (operands r).val < live.length),
      (∀ s ∈ state, 42 ≤ s.controls.length ∧ (∀ entry ∈ s.controls, entry.length ≤ 2) ∧ s.pads.length = ambient) →
      let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
      let context := tup [header,tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),
        wireList (List.ofFn operands),tup live]
      let finish (s : NativeCCZKeyState v) :=
        let member := s.verifierState.member 0 0
        let place := targetCCZSurvivorPlacement G member
        let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
        tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origin r)) live)
      f (tup [context,encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
        encOpt (state.map finish) := by
  obtain ⟨complete,hComplete,hC⟩ := targetCCZCompleteLivePackets_polytime
  obtain ⟨update,hUpdate,hU⟩ := targetCCZLiveUpdate_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let cell j := field j ∘ pair 0
  have hCell (j : Fin 5) : PolyTimeComputable (cell j) := (hField j).comp (hPair 0)
  let body (w : Str) := complete (tup [cell 0 w,cell 1 w,cell 2 w,pair 1 w])
  have hBody : PolyTimeComputable body := by
    apply hComplete.comp
    apply tuple_polytime [cell 0,cell 1,cell 2,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hCell _ | exact hPair _
  let write (w : Str) := update (tup [cell 3 w,body w,cell 4 w])
  have hWrite : PolyTimeComputable write := by
    apply hUpdate.comp
    apply tuple_polytime [cell 3,body,cell 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hCell _ | exact hBody
  let result (w : Str) := true :: write w
  have hResult : PolyTimeComputable result := (StringTransducers.prepend_polytime [true]).comp hWrite
  obtain ⟨f,hf,h⟩ := nativeVerifierStateBind_polytime hResult
  refine ⟨f,hf,?_⟩
  intro v base height ambient n roster R incoming G fallback state operands live hLive hShapes header context finish
  rw [h]
  cases state with
  | none => rfl
  | some s =>
    obtain ⟨hCount,hDigits,hSize⟩ := hShapes s rfl
    let member := s.verifierState.member 0 0
    let place := targetCCZSurvivorPlacement G member
    let origins (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    let w := tup [context,s.verifierState.code]
    let a : Fin 5 → Str := ![header,tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),
      wireList (List.ofFn operands),tup live]
    have hA (j : Fin 5) : cell j w = a j :=
      (congrArg (field j) (hP 0 ![context,s.verifierState.code])).trans (hF j a)
    have hState : pair 1 w = s.verifierState.code := hP 1 ![context,s.verifierState.code]
    have hPlace (r : Fin 3) : R.packet (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r)) =
        tup [wireList (List.ofFn fun j => place (r,j)),G.initialKey (targetCCZSurvivorAddress member r)] :=
      G.recordAt (targetCCZSurvivorAddress member r)
    have hBody' : body w = tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (s.live place origins r)) := by
      change complete (tup [cell 0 w,cell 1 w,cell 2 w,pair 1 w]) = _
      rw [hA,hA,hA,hState]
      exact hC R incoming fallback s place (G.initialKey ∘ targetCCZSurvivorAddress member) hCount hDigits hSize hPlace
    change true :: update (tup [cell 3 w,body w,cell 4 w]) = _
    rw [hA 3,hBody',hA 4]
    have hAt := hU operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origins r)) live hLive
    exact congrArg (fun payload => true::payload) hAt

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZLocalBank


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TriorthogonalCCZ CCZInjection

/-- The target gate and the native single-invocation proof use identical
packet slots. The latter numbers its full bank before selecting a member. -/
def targetCCZLocalBank : UseBankPacket ≃ (Fin 6 ⊕ TargetCCZAuxPacket) where
  toFun
    | .inl r => .inl r
    | .inr (.inl (g,s)) => .inr (.hadamard g s)
    | .inr (.inr (.inl (g,e))) => .inr (.gadget g e)
    | .inr (.inr (.inr (g,s))) => .inr (.lower g s)
  invFun
    | .inl r => .inl r
    | .inr (.hadamard g s) => .inr (.inl (g,s))
    | .inr (.gadget g e) => .inr (.inr (.inl (g,e)))
    | .inr (.lower g s) => .inr (.inr (.inr (g,s)))
  left_inv := by rintro (r | (⟨g,s⟩ | (⟨g,e⟩ | ⟨g,s⟩))) <;> rfl
  right_inv := by rintro (r | (⟨g,s⟩ | ⟨g,e⟩ | ⟨g,s⟩)) <;> rfl

theorem targetCCZLocalBank_apply (p : UseBankPacket) :
    targetCCZLocalBank p = Sum.map id TargetCCZAuxPacket.fromUseAddress (nativeLocalBankResolve 0 p) := by
  rcases p with r | (⟨g,s⟩ | (⟨g,e⟩ | ⟨g,s⟩))
  · rfl
  · exact congrArg Sum.inr (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g s)).symm
  · rfl
  · rfl

/-- Every chronologically selected member of a target CCZ uses the same
relative read slot as the physical single-invocation gadget. -/
theorem targetCCZLocalBank_readRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    targetCCZLocalBank (nativeLocalUseRole split tracks selected 0 s r) = targetCCZReadAddress split tracks selected s r := by
  rw [targetCCZLocalBank_apply,nativeLocalUseRole_resolve]
  rfl

/-- The checked single-invocation operator acts on the same physical wires
as the target command, including all of its selected auxiliary packets. -/
noncomputable def targetCCZLocalBankPlace {width ambient : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin width ↪ Fin ambient) :
    Fin (Fintype.card UseBankPacket) × Fin width ↪ Fin ambient :=
  (((useBankPacketIndex.symm.trans targetCCZLocalBank).toEmbedding).prodMap (Function.Embedding.refl _)).trans place

theorem targetCCZLocalBank_eval {v ambient : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (s : Fin 10) :
    nativeLocalUseEval split tracks selected 0 s (targetCCZLocalBankPlace place) =
      packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (targetCCZReadPlacement split tracks selected s place) := by
  dsimp only [nativeLocalUseEval]
  apply congrArg (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s))
  apply Function.Embedding.ext
  intro p
  change place (targetCCZLocalBank (useBankPacketIndex.symm (useBankPacketIndex (nativeLocalUseRole split tracks selected 0 s p.1))),p.2) =
    place (targetCCZReadAddress split tracks selected s p.1,p.2)
  rw [Equiv.symm_apply_apply,targetCCZLocalBank_readRole]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetLiveLookup


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout

private theorem cvqcPrivate11_targetLiveLookup_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧
      ∀ (request : Str) (live : List Str) (i : ℕ) (hi : i < live.length),
        f request = unary i → g (tup [request,tup live]) = tup [unary i,live[i]] := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let index := f ∘ field 0
  have hIndex : PolyTimeComputable index := hf.comp (hField 0)
  let packet (w : Str) := lookup (tup [index w,field 1 w])
  have hPacket : PolyTimeComputable packet := hLookup.comp (hIndex.tup2 (hField 1))
  refine ⟨fun w => tup [index w,packet w],hIndex.tup2 hPacket,?_⟩
  intro request live i hi hRequest
  let w := tup [request,tup live]
  have hIndex' : index w = unary i := (congrArg f (hF 0 ![request,tup live])).trans hRequest
  change tup [index w,lookup (tup [index w,field 1 w])] = _
  rw [hIndex',show field 1 w = tup live from hF 1 ![request,tup live],hl _ _ hi]

/-- Select the current H operand from the changing logical packet table.
Its logical index stays fixed even when its physical endpoint changes. -/
theorem targetHadamardLiveLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
      (live : List Str) (hLive : q.val < live.length), (compiledTargetWord lam C)[i] = .h q →
      f (tup [tup [commonInput lam C,unary i.val],tup live]) = tup [unary q.val,live[q.val]] := by
  obtain ⟨schedule,hSchedule,hs⟩ := targetHadamardSchedule_polytime
  obtain ⟨wire,hWire,hw⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := cvqcPrivate11_targetLiveLookup_polytime (hWire.comp hSchedule)
  refine ⟨f,hf,?_⟩
  intro lam C i q live hLive hGate
  apply h _ _ _ hLive
  change wire (schedule (tup [commonInput lam C,unary i.val])) = _
  rw [hs lam C i q hGate]
  exact hw ![unary q.val,unary (targetInstructionRosterBase lam C i.val)]

/-- Select the current terminal packet by its original output ordinal,
including permutations and omissions in the target output list. -/
theorem targetTerminalLiveLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (targetTerminalWires lam C).length) (live : List Str)
      (hLive : ((targetTerminalWires lam C)[i]).val < live.length),
      f (tup [tup [commonInput lam C,unary i.val],tup live]) =
        tup [unary ((targetTerminalWires lam C)[i]).val,live[((targetTerminalWires lam C)[i]).val]] := by
  obtain ⟨outputs,hOutputs,ho⟩ := targetTerminalWires_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let wire (w : Str) := lookup (tup [pair 1 w,outputs (pair 0 w)])
  have hWire : PolyTimeComputable wire := hLookup.comp ((hPair 1).tup2 (hOutputs.comp (hPair 0)))
  obtain ⟨f,hf,h⟩ := cvqcPrivate11_targetLiveLookup_polytime hWire
  refine ⟨f,hf,?_⟩
  intro lam C i live hLive
  let x := commonInput lam C
  let w := tup [x,unary i.val]
  refine h w live ((targetTerminalWires lam C)[i]).val hLive ?_
  change lookup (tup [pair 1 w,outputs (pair 0 w)]) = _
  rw [show pair 1 w = unary i.val from hP 1 ![x,unary i.val],show pair 0 w = x from hP 0 ![x,unary i.val],
    ho,wireList,hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetNativeReply


set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open TrapCode TriorthogonalCCZ CCZInjection Distillation

private theorem cvqcPrivate12_constantWord_polytime (word : Str) : PolyTimeComputable (fun _ : Str => word) := by
  have h : StringTransducers.rewriteBits word [] (fun _ => []) = fun _ => word := by
    funext w
    simp [StringTransducers.rewriteBits,List.flatMap_eq_nil_iff]
  rw [← h]
  exact StringTransducers.rewriteBits_polytime ..

/-- A successful read replaces one live record with the surviving packet's
address and its updated private key. Rejection has the canonical encoding. -/
theorem framedPacketUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (records : List Str) (i : ℕ) (address : Str) (result : Option Str), i < records.length →
      f (tup [tup records,unary i,address,encOpt result]) =
        encOpt (result.map fun key => tup (records.set i (tup [address,key]))) := by
  obtain ⟨replace,hReplace,hr⟩ := framedListSet_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨subOne,hSubOne,hd⟩ := sub (argument (0 : Fin 1)) (constant 1)
  obtain ⟨select,hSelect,hsel⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let step (start : Option Bool) (b : Bool) := start.or (some b)
  let first (w : Str) := unary ((w.foldl step none).getD false).toNat
  have hFirst : PolyTimeComputable first := FiniteStateReadout.polytime step
    (fun s => unary (s.getD false).toNat) none
  have hFold (w : Str) (a : Option Bool) : w.foldl step a = a.or w.head? := by
    induction w generalizing a with
    | nil => cases a <;> rfl
    | cons b bs ih => rw [List.foldl_cons,ih]; cases a <;> rfl
  let flag := first ∘ field 3
  have hFlag : PolyTimeComputable flag := hFirst.comp (hField 3)
  let len := subOne ∘ selfDelim ∘ (fun w : Str => unary w.length) ∘ field 3
  have hLen : PolyTimeComputable len :=
    hSubOne.comp (StringTransducers.selfDelim_polytime.comp (unaryLength_polytime.comp (hField 3)))
  let payload (w : Str) := slice (tup [field 3 w,unary 1,len w])
  have hPayload : PolyTimeComputable payload := by
    apply hSlice.comp
    apply tuple_polytime [field 3,fun _ => unary 1,len]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact cvqcPrivate12_constantWord_polytime _
    · exact hLen
  let value (w : Str) := tup [field 2 w,payload w]
  have hValue : PolyTimeComputable value := (hField 2).tup2 hPayload
  let update (w : Str) := true :: replace (tup [field 0 w,field 1 w,value w])
  have hUpdate : PolyTimeComputable update := by
    apply (StringTransducers.prepend_polytime [true]).comp
    apply hReplace.comp
    apply tuple_polytime [field 0,field 1,value]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact hValue
  let options (w : Str) := tup [[false],update w]
  have hOptions : PolyTimeComputable options := (cvqcPrivate12_constantWord_polytime [false]).tup2 hUpdate
  refine ⟨fun w => select (tup [flag w,options w]),hSelect.comp (hFlag.tup2 hOptions),?_⟩
  intro records i address result hi
  let a : Fin 4 → Str := ![tup records,unary i,address,encOpt result]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hFlag' : flag w = unary result.isSome.toNat := by
    change unary (((field 3 w).foldl step none).getD false).toNat = _
    rw [show field 3 w = encOpt result from hA 3,hFold]
    cases result <;> rfl
  change select (tup [flag w,tup [[false],update w]]) = _
  rw [hFlag']
  cases result with
  | none => exact hsel _ 0 (by simp)
  | some key =>
    have hLen' : len w = unary key.length := by
      change subOne (selfDelim (unary (field 3 w).length)) = _
      rw [show field 3 w = true::key from hA 3,List.length_cons]
      have hIn : selfDelim (unary (key.length+1)) = input ![key.length+1] := by simp [input,tup]
      rw [hIn,hd]
      rfl
    have hPayload' : payload w = key := by
      change slice (tup [field 3 w,unary 1,len w]) = _
      rw [show field 3 w = true::key from hA 3,hLen',hs (true::key) 1 key.length (by simp [Nat.add_comm])]
      simp
    have hUpdate' : update w = encOpt (some (tup (records.set i (tup [address,key])))) := by
      change true :: replace (tup [field 0 w,field 1 w,tup [field 2 w,payload w]]) = _
      rw [show field 0 w = tup records from hA 0,show field 1 w = unary i from hA 1,
        show field 2 w = address from hA 2,hPayload',hr _ _ _ hi]
      rfl
    change select (tup [unary 1,tup [[false],update w]]) = _
    rw [hsel _ 1 (by simp),hUpdate']
    rfl

/-- Check the actual padded Hadamard Bell reply and atomically update the
logical wire's active packet with the surviving H endpoint and new pad. -/
theorem targetHadamardAdvance_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (input first second : Pad (Positions v))
      (raw : Qubits (2*(3*7^v))) (padding : Str)
      (records : List Str) (i : ℕ) (address : Str), i < records.length →
      f (tup [tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![input,first],
        nativePacketKey second,List.ofFn raw++padding],tup records,unary i,address]) =
        encOpt ((decodeBell v π input first (nativeBellRawPair (pairs := 1) raw 0)).map
          fun b => tup (records.set i (tup [address,nativePacketKey (absorbLogicalFrame π second b.1 b.2)]))) := by
  obtain ⟨reply,hReply,hr⟩ := nativeHadamardReadReply_polytime
  obtain ⟨update,hUpdate,hu⟩ := framedPacketUpdate_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let args (w : Str) := tup [field 1 w,field 2 w,field 3 w,reply (field 0 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 1,field 2,field 3,reply ∘ field 0]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hReply.comp (hField 0)
  refine ⟨update ∘ args,hUpdate.comp hArgs,?_⟩
  intro v π input first second raw padding records i address hi
  let request := tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys ![input,first],
    nativePacketKey second,List.ofFn raw++padding]
  let a : Fin 4 → Str := ![request,tup records,unary i,address]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  change update (tup [field 1 w,field 2 w,field 3 w,reply (field 0 w)]) = _
  rw [show field 1 w = tup records from hA 1,show field 2 w = unary i from hA 2,
    show field 3 w = address from hA 3,show field 0 w = request from hA 0]
  have hReply' := hr π input first second raw padding
  change reply request = _ at hReply'
  rw [hReply',hu _ _ _ _ hi]
  simp only [Option.map_map,Function.comp_def]

/-- Decode the terminal Z packet from its complete physical prefix. Extra
bits in the interpreter's publicly padded report do not change the result. -/
theorem targetTerminalReadReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (pad : Pad (Positions v)) (raw : Report v) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey pad,
        wordStr (flatTrapReport raw)++padding]) = encOptBool (MeasurementBasis.z.decode v π pad raw) := by
  obtain ⟨decode,hDecode,hd⟩ := nativeTrapReportFromPermutation_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let size := width ∘ selfDelim ∘ field 0
  have hSize : PolyTimeComputable size := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let data (w : Str) := slice (tup [field 3 w,[],size w])
  have hData : PolyTimeComputable data := by
    apply hSlice.comp
    apply tuple_polytime [field 3,fun _ => [],size]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 3
    · exact cvqcPrivate12_constantWord_polytime []
    · exact hSize
  let args (w : Str) := tup [field 0 w,[],field 1 w,data w,field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,fun _ => [],field 1,data,field 2]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact cvqcPrivate12_constantWord_polytime [] | exact hData
  refine ⟨decode ∘ args,hDecode.comp hArgs,?_⟩
  intro v π pad raw padding
  let rawWord := wordStr (flatTrapReport raw)
  let a : Fin 4 → Str := ![unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey pad,rawWord++padding]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hSize' : size w = unary (3*7^v) := by
    change width (selfDelim (field 0 w)) = _
    rw [show field 0 w = unary (7^v) from hA 0]
    have hIn : selfDelim (unary (7^v)) = input ![7^v] := by simp [input,tup]
    rw [hIn,hw]
    rfl
  have hLen : rawWord.length = 3*7^v := List.length_ofFn
  have hData' : data w = rawWord := by
    change slice (tup [field 3 w,unary 0,size w]) = _
    rw [show field 3 w = rawWord++padding from hA 3,hSize',
      hs (rawWord++padding) 0 (3*7^v) (by simp [hLen]),List.drop_zero,← hLen,List.take_left]
  change decode (tup [field 0 w,[],field 1 w,data w,field 2 w]) = _
  rw [hA 0,hA 1,hA 2,hData']
  exact hd v .z π pad raw

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPreparedPackets


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeProgramEncoding
open RealCompilerLayout Distillation TriorthogonalCCZ

noncomputable section

/-- A live packet uses the original first leaf's addresses and the
replayed root key for exactly those ordered coordinates. -/
def targetPreparedPacketRecord {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (keys : List Str) (height : ℕ) (hLeaf : 0 < L.selected.length) (row : Fin k.logicalWires) : Str :=
  tup [wireList (List.ofFn (preparationLeafPacket L ⟨0,hLeaf⟩ row)),
    nativePacketKey (distillationReplayPacketKey (k.distillationOrientation v) (L.distillationBank keys) 0 height row)]

/-- Extract a live target packet from the exact accepted preparation
roster. The public addresses come from the original first leaf. The key
is replayed from the private terminal records of the whole selected bank. -/
theorem targetPreparedPacket_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
        (L : PreparationLeafPlacement kind v base ambient sourceRounds plans) (keys roster : List Str)
        (height job : ℕ) (row : Fin kind.logicalWires) (hJob : job < roster.length) (hLeaf : 0 < L.selected.length),
        4^height ≤ L.selected.length →
        (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
          (L.copyIndex j).val 0+kind.resourceRows v ≤ keys.length) →
        (∀ w ∈ keys, w.length ≤ 2) →
        roster[job] = distillationKeyRecords (L.distillationBank keys) →
        f (tup [unary (3*7^v),unary (4^height),unary job,unary row.val,tup roster]) =
          targetPreparedPacketRecord L keys height hLeaf row := by
  obtain ⟨address,hAddress,ha⟩ := cczRosterPacketLookup_polytime
  obtain ⟨readKeys,hReadKeys,hk⟩ := PreparationLeafPlacement.rootPacketKeysFromRecords_polytime kind
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have he (s : Str) : empty s = unary 0 := by simp [empty,StringTransducers.rewriteBits,unary]
  let bank (w : Str) := lookup (tup [field 2 w,field 4 w])
  have hBank : PolyTimeComputable bank := hLookup.comp ((hField 2).tup2 (hField 4))
  let af := [empty,field 2,field 3,field 0,field 4]
  let addresses (w : Str) := address (tup (af.map fun fn => fn w))
  have hAddresses : PolyTimeComputable addresses := by
    apply hAddress.comp
    apply tuple_polytime af
    intro fn hFn
    simp only [af,List.mem_cons,List.not_mem_nil,or_false] at hFn
    rcases hFn with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hEmpty | exact hField _
  let kf := [field 0,empty,field 1,bank]
  let rootKeys (w : Str) := readKeys (tup (kf.map fun fn => fn w))
  have hRootKeys : PolyTimeComputable rootKeys := by
    apply hReadKeys.comp
    apply tuple_polytime kf
    intro fn hFn
    simp only [kf,List.mem_cons,List.not_mem_nil,or_false] at hFn
    rcases hFn with rfl | rfl | rfl | rfl
    all_goals first | exact hEmpty | exact hBank | exact hField _
  let packetKey (w : Str) := lookup (tup [field 3 w,rootKeys w])
  refine ⟨fun w => tup [addresses w,packetKey w],
    hAddresses.tup2 (hLookup.comp ((hField 3).tup2 hRootKeys)),?_⟩
  intro v base ambient sourceRounds plans L keys roster height job row hJob hLeaf hFit hWidths hDigits hRoster
  let n := 3*7^v
  let a : Fin 5 → Str := ![unary n,unary (4^height),unary job,unary row.val,tup roster]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  let leaf : Fin L.selected.length := ⟨0,hLeaf⟩
  let wires := List.ofFn (fun i : Fin (kind.resourceRows v) => unary (L.wire leaf i).val)
  let firstKey := mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex leaf).val 0
  let writtenKeys := tup ((keys.drop firstKey).take (kind.resourceRows v))
  have hLeafBank : ∃ tail : List Str,
      distillationKeyRecords (L.distillationBank keys) = tup (tup [tup wires,writtenKeys] :: tail) := by
    let rows := preparationSelectedRunBank kind v base L.first
      (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected
    have hPos : 0 < rows.length := by simpa [rows,preparationSelectedRunBank] using hLeaf
    refine ⟨rows.drop 1,?_⟩
    have hHead : rows[0] = tup [tup wires,writtenKeys] := by
      refine (L.record_eq keys leaf).trans ?_
      simp only [wireList,List.map_ofFn,Function.comp_def]
      rfl
    rw [L.distillationBank_encode keys]
    change tup rows = _
    have hCons : rows = rows[0] :: rows.drop 1 := by
      simpa only [List.drop_zero] using List.drop_eq_getElem_cons hPos
    exact congrArg tup (hCons.trans (congrArg (fun head => head :: rows.drop 1) hHead))
  obtain ⟨tail,hTail⟩ := hLeafBank
  have hAddr : addresses w = wireList (List.ofFn (preparationLeafPacket L leaf row)) := by
    change address (tup [empty w,field 2 w,field 3 w,field 0 w,field 4 w]) = _
    rw [he,hA,hA,hA,hA]
    have hWidth : row.val*n+n ≤ wires.length := by
      rw [List.length_ofFn,← Nat.succ_mul]
      exact Nat.mul_le_mul_right n row.isLt
    exact (ha roster wires writtenKeys tail 0 job row.val n (by simpa using hJob)
      (by simpa only [Nat.zero_add] using hRoster.trans hTail) hWidth).trans (preparationLeafPacket_code L leaf row)
  have hBank' : bank w = distillationKeyRecords (L.distillationBank keys) := by
    change lookup (tup [field 2 w,field 4 w]) = _
    rw [show field 2 w = unary job from hA 2,show field 4 w = tup roster from hA 4,hl _ _ hJob,hRoster]
  let masks := distillationReplayPacketKey (kind.distillationOrientation v) (L.distillationBank keys) 0 height
  have hKey : rootKeys w = nativePacketKeys masks := by
    change readKeys (tup [field 0 w,empty w,field 1 w,bank w]) = _
    rw [hA,he,hA,hBank',L.distillationBank_encode keys]
    exact hk L keys 0 height (by simpa using hFit) hWidths hDigits
  have hPacket : packetKey w = nativePacketKey (masks row) := by
    change lookup (tup [field 3 w,rootKeys w]) = _
    rw [show field 3 w = unary row.val from hA 3,hKey,nativePacketKeys,hl _ _ (by simp),List.getElem_ofFn]
  change tup [addresses w,packetKey w] = _
  rw [hAddr,hPacket]
  rfl

end
end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetRetainedKeys


set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ TrapCode UnaryTupleArithmetic

/-- Build live Section 11 resource packets with the addresses retained by
Section 10 and the final pads from its actual typed key store. -/
noncomputable def targetRetainedPackets {v ambient : ℕ} {roster : List Str}
    (place : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (origins : Fin 3 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) : List Str :=
  List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (s.live place origins r)

/-- Attach the final retained mask to each original packet row. A
rejected Section 10 state remains rejected before any target gate. -/
theorem targetRetainedPackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (place : Fin 3 × Fin (3*7^v) ↪ Fin ambient)
      (origins : Fin 3 → NativeRosterKeyOrigin v roster) (state : Option (NativeCCZKeyState v)),
      (∀ s ∈ state, s.pads.length = ambient) →
      f (tup [tup [unary (3*7^v),tup roster,tup (List.ofFn fun r => (origins r).code),packetRows place],
        encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
        encOpt (state.map fun s => tup (targetRetainedPackets place origins s)) := by
  obtain ⟨load,hLoad,hl⟩ := nativePlacedCurrentKeys_polytime 3
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose row hRow hR using (fun j : Fin 3 => tupField_polytime j)
  let fieldAt (j : Fin 4) := field j ∘ pair 0
  have hFieldAt (j : Fin 4) : PolyTimeComputable (fieldAt j) := (hField j).comp (hPair 0)
  let pads := pair 0 ∘ pair 1
  have hPads : PolyTimeComputable pads := (hPair 0).comp (hPair 1)
  let fields := [fieldAt 0,fieldAt 1,fieldAt 2,fieldAt 3,pads]
  let keys (w : Str) := load (tup (fields.map fun fn => fn w))
  have hKeys : PolyTimeComputable keys := by
    apply hLoad.comp
    apply tuple_polytime fields
    intro fn hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hFieldAt _ | exact hPads
  let packet (r : Fin 3) (w : Str) := tup [row r (fieldAt 3 w),row r (keys w)]
  have hPacket (r : Fin 3) : PolyTimeComputable (packet r) :=
    ((hRow r).comp (hFieldAt 3)).tup2 ((hRow r).comp hKeys)
  let pack (w : Str) := tup ((List.ofFn packet).map fun fn => fn w)
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime (List.ofFn packet)
    intro fn hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hPacket i
  let step (w : Str) := true :: pack w
  have hStep : PolyTimeComputable step := (StringTransducers.prepend_polytime [true]).comp hPack
  obtain ⟨f,hf,hr⟩ := nativeVerifierStateBind_polytime hStep
  refine ⟨f,hf,?_⟩
  intro v ambient roster place origin state hLen
  let rows := packetRows place
  let a : Fin 4 → Str := ![unary (3*7^v),tup roster,tup (List.ofFn fun r => (origin r).code),rows]
  let context := tup (List.ofFn a)
  change f (tup [context,encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) = _
  rw [hr]
  cases state with
  | none => rfl
  | some s =>
    let st := s.verifierState
    let b : Fin 2 → Str := ![context,st.code]
    let w := tup (List.ofFn b)
    have hAt (j : Fin 4) : fieldAt j w = a j := by
      change field j (pair 0 w) = _
      exact (congrArg (field j) (hP 0 b)).trans (hF j a)
    have hStore : pads w = tup st.pads := by
      change pair 0 (pair 1 w) = _
      rw [show pair 1 w = st.code from hP 1 b]
      exact hP 0 ![tup st.pads,tup st.controls]
    have hSt : st.pads.length = ambient := by
      simpa [st,NativeCCZKeyState.verifierState] using hLen s (by simp)
    have hLoad' : keys w = nativePacketKeys (s.live place origin) := by
      change load (tup [fieldAt 0 w,fieldAt 1 w,fieldAt 2 w,fieldAt 3 w,pads w]) = _
      rw [hAt,hAt,hAt,hAt,hStore]
      exact (hl origin place st.pads hSt).trans (s.liveKeys_code place origin)
    have hRows (r : Fin 3) : row r rows = wireList (List.ofFn fun j => place (r,j)) :=
      hR r (fun q => wireList (List.ofFn fun j => place (q,j)))
    have hOne (r : Fin 3) : packet r w = targetLivePacket (fun j => place (r,j)) (s.live place origin r) := by
      change tup [row r (fieldAt 3 w),row r (keys w)] = _
      rw [show fieldAt 3 w = rows from hAt 3,hRows,hLoad']
      rw [show row r (nativePacketKeys (s.live place origin)) = nativePacketKey (s.live place origin r) from
        hR r (fun q => nativePacketKey (s.live place origin q))]
      rfl
    change true :: tup ((List.ofFn packet).map fun fn => fn w) =
      true :: tup (targetRetainedPackets place origin s)
    simp only [targetRetainedPackets,List.map_ofFn,Function.comp_def,hOne]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedGeometry


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace QSampVerif

open QAlgorithms.Complexity Distillation TriorthogonalCCZ TrapCode

/-- The original auxiliary job and its in-job physical packet row
uniquely identify the resource packet. -/
theorem TargetCCZAuxPacket.jobRow_injective :
    Function.Injective (fun p : TargetCCZAuxPacket => (p.jobOffset,p.row.val)) := by
  intro p q h
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  cases p <;> cases q
  all_goals simp only [TargetCCZAuxPacket.jobOffset,TargetCCZAuxPacket.row] at hf hs
  · rename_i g e g' e'
    have hg : g = g' := Fin.ext (Nat.add_left_cancel hf)
    exact congrArg₂ TargetCCZAuxPacket.hadamard hg (Fin.ext hs)
  · rename_i g e g' e'
    have := g.isLt
    have := g'.isLt
    omega
  · rename_i g e g' e'
    have := g.isLt
    omega
  · rename_i g e g' e'
    have := g.isLt
    have := g'.isLt
    omega
  · rename_i g e g' e'
    have hg : g = g' := Fin.ext (Nat.add_left_cancel hf)
    have he := PreparationTreeKind.cnotGadgetEndpoints.injective (Fin.ext hs)
    exact congrArg₂ TargetCCZAuxPacket.gadget hg he
  · rename_i g e g' e'
    have := g.isLt
    omega
  · rename_i g e g' e'
    have := g'.isLt
    omega
  · rename_i g e g' e'
    have := g'.isLt
    omega
  · rename_i g e g' e'
    have := e.isLt
    have := e'.isLt
    exact congrArg₂ TargetCCZAuxPacket.lower (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Every fresh target injection wire has an exact address in the
original preparation roster's first selected leaf of the appropriate job. -/
def targetCCZFreshPreparedAddress (v depth : ℕ) (before after : List PreparationTreeKind)
    (p : TargetCCZAuxPacket) (j : Fin (3*7^v)) : PreparedRosterAddress v depth (cczGlobalJobs depth before after) :=
  let job := targetCCZGlobalUseAuxJob depth before after p
  let h := targetCCZGlobalUseAuxJob_kind depth before after p
  ⟨job,⟨0,by
    rw [h]
    cases p <;> simp only [TargetCCZAuxPacket.kind,PreparationTreeKind.realCopies,PreparationTreeKind.arity] <;> positivity⟩,
    finProdFinEquiv (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) p.row,j)⟩

/-- No two fresh native target packets reuse the same physical wire. -/
theorem targetCCZFreshPreparedAddress_injective (v depth : ℕ) (before after : List PreparationTreeKind) :
    Function.Injective (fun q : TargetCCZAuxPacket × Fin (3*7^v) => targetCCZFreshPreparedAddress v depth before after q.1 q.2) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have hJob := congrArg (fun k : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => k.1.val) h
  have hRow := congrArg (fun k : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => k.2.2.val) h
  let n := 3*7^v
  have hn : 0 < n := by positivity
  change before.length+p.jobOffset = before.length+q.jobOffset at hJob
  change i.val+n*p.row.val = j.val+n*q.row.val at hRow
  have hOrd : p.row.val = q.row.val := by
    have he := congrArg (fun k => k/n) hRow
    simpa only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt (show i.val < n from i.isLt),
      Nat.div_eq_of_lt (show j.val < n from j.isLt),Nat.zero_add] using he
  have hp : p = q := TargetCCZAuxPacket.jobRow_injective (Prod.ext (Nat.add_left_cancel hJob) hOrd)
  have hi : i = j := Fin.ext (by rw [hOrd] at hRow; exact Nat.add_right_cancel hRow)
  exact Prod.ext hp hi

private theorem cvqcPrivate15_castLeafFirstPacket_apply {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k')
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (r : Fin k'.logicalWires) (j : Fin (3*7^v))
    (hOld : 0 < L.selected.length) (hNew : 0 < (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans).selected.length) :
    preparationLeafPacket (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans) ⟨0,hNew⟩ r j =
      L.wire ⟨0,hOld⟩ (finProdFinEquiv (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r,j)) := by
  cases h
  rfl

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Translate the actual target auxiliary address through the global
accepted preparation geometry. -/
noncomputable def targetUseFreshPlacement : TargetCCZAuxPacket × Fin (3*7^v) ↪ Fin ambient :=
  (⟨fun q => targetCCZFreshPreparedAddress v depth before after q.1 q.2,
    targetCCZFreshPreparedAddress_injective v depth before after⟩ :
      TargetCCZAuxPacket × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after)).trans
    (preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit)

/-- The physical selector and the literal raw lookup identify exactly
the same ordered coordinates of the first selected leaf. -/
theorem targetUseFreshPlacement_eq (p : TargetCCZAuxPacket) (j : Fin (3*7^v))
    (hLeaf : 0 < (P.targetUseLeaf p).selected.length) :
    P.targetUseFreshPlacement (p,j) = preparationLeafPacket (P.targetUseLeaf p) ⟨0,hLeaf⟩ p.row j := by
  let jobs := cczGlobalJobs depth before after
  let job := targetCCZGlobalUseAuxJob depth before after p
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π jobs
    P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hCount : L.selected.length = jobs[job].realCopies depth :=
    preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hOld : 0 < L.selected.length := by
    rw [hCount]
    exact pow_pos (by cases jobs[job] <;> decide) _
  exact (cvqcPrivate15_castLeafFirstPacket_apply (targetCCZGlobalUseAuxJob_kind depth before after p) L p.row j hOld hLeaf).symm

/-- The exact accepted records of all target auxiliaries agree with the
independently injective global physical preparation map. -/
theorem targetAuxiliaryBank_physical (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) :
    ∃ R : TargetCCZAuxiliaryBank v before.length depth P.roster,
      ∀ (p : TargetCCZAuxPacket) (_hLeaf : 0 < (P.targetUseLeaf p).selected.length),
        R.packet p = targetLivePacket (fun j => P.targetUseFreshPlacement (p,j))
          (nativePreparedPacketKeys p.kind v ((P.targetUseLeaf p).distillationBank P.keys) 0 depth p.row) := by
  obtain ⟨R,h⟩ := P.targetAuxiliaryBank_exists hDigits
  refine ⟨R,fun p hLeaf => ?_⟩
  rw [h p hLeaf]
  apply congrArg (fun place => targetLivePacket place _)
  funext j
  exact (P.targetUseFreshPlacement_eq p j hLeaf).symm

/-- Place the six already live CCZ inputs together with the fresh jobs.
The incoming packets may come from any earlier accepted roster jobs or
from the retained Section 10 root. Their jobs must be outside this
invocation's fresh auxiliary interval. -/
theorem targetInjectionGeometry_exists (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (incoming : Fin 6 × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after))
    (hSeparate : ∀ q (p : TargetCCZAuxPacket), (incoming q).1.val ≠ before.length+p.jobOffset)
    (keys : RegisterKeys v 6) :
    let globalPlace := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let inRows (r : Fin 6) := targetLivePacket (fun j => globalPlace (incoming (r,j))) (keys r)
    ∃ (R : TargetCCZAuxiliaryBank v before.length depth P.roster) (G : TargetCCZInjectionGeometry R inRows ambient),
      (∀ r j, G.place (.inl r,j) = globalPlace (incoming (r,j))) ∧
        ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j) := by
  intro globalPlace inRows
  obtain ⟨R,hRows⟩ := P.targetAuxiliaryBank_physical hDigits
  let choose (p : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v)) :=
    match p.1 with
    | .inl r => incoming (r,p.2)
    | .inr r => targetCCZFreshPreparedAddress v depth before after r p.2
  have hUnique : Function.Injective choose := by
    rintro ⟨a,j⟩ ⟨b,k⟩ he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h := incoming.injective he
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst h))
          (congrArg (fun u : Fin 6 × Fin (3*7^v) => u.2) h)
      | inr b =>
        exact (hSeparate (a,j) b (congrArg (fun p => p.1.val) he)).elim
    | inr a =>
      cases b with
      | inl b =>
        exact (hSeparate (b,k) a (congrArg (fun p => p.1.val) he.symm)).elim
      | inr b =>
        have h := targetCCZFreshPreparedAddress_injective v depth before after (a₁ := (a,j)) (a₂ := (b,k)) he
        exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst h))
          (congrArg (fun u : TargetCCZAuxPacket × Fin (3*7^v) => u.2) h)
  let place := (⟨choose,hUnique⟩ :
    (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after)).trans globalPlace
  let mask (p : TargetCCZAuxPacket) := nativePreparedPacketKeys p.kind v
    ((P.targetUseLeaf p).distillationBank P.keys) 0 depth p.row
  let initialKey := Sum.elim (fun r => nativePacketKey (keys r)) (fun p => nativePacketKey (mask p))
  let G : TargetCCZInjectionGeometry R inRows ambient :=
    { place := place
      initialKey := initialKey
      recordAt := fun p => by
        cases p with
        | inl p => rfl
        | inr p => exact hRows p (P.targetUseLeaf_nonempty p) }
  exact ⟨R,G,fun _ _ => rfl,fun _ _ => rfl⟩

end TriorthogonalCCZ.CCZGlobalPreparationLayout

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZRootPackets


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ TrapCode

theorem cczTreeRoot_ordinal {depth : ℕ} (h : 0 < depth) :
    (cczTreeNodeOrdinal (cczTreeRoot h)).val = cczDistillationNodes depth-1 := by
  change (cczTreeNodeOrder depth).idxOf (cczTreeRoot h) = _
  rw [cczTreeNodeOrder_ordinal,cczTreeNodeOrder_length]
  change cczDistillationNodes depth-(cczTreeNodeOrder 1).length+0 = _
  rw [cczTreeNodeOrder_length]
  rfl

/-- The physical three packets surviving the original Section 10 root,
using its final authenticated member controls in the original node table. -/
noncomputable def targetCCZRootPlacement {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth) (first : ℕ)
    (s : NativeCCZKeyState v) : Fin 3 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (cczRetainedPacket (cczTreeRoot hDepth) (cczStateMembers first s.verifierState)) P.place

/-- The original roster record continues to identify the selected
endpoint even after the Section 10 feedback has updated its private pad. -/
noncomputable def targetCCZRootOrigin {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth) (first : ℕ)
    (s : NativeCCZKeyState v) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) (r : Fin 3) : NativeRosterKeyOrigin v P.roster :=
  let root := cczTreeRoot hDepth
  P.originalPacketKey (root.retainedPacket (cczStateMembers first s.verifierState) r) hDigits

/-- Extract the three surviving magic packets directly from the actual
Section 10 state, original root address and accepted roster. This
preserves both original coordinates and current typed Pauli pads. -/
theorem targetCCZRootPackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
      (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth) (rootIndex : ℕ)
      (state : Option (NativeCCZKeyState v)) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2),
      (∀ s ∈ state, s.pads.length = ambient ∧
        42*((rootIndex+1)*cczDistillationNodes depth) ≤ s.controls.length ∧
        ∀ d ∈ s.controls,d.length ≤ 2) →
      let first := rootIndex*cczDistillationNodes depth
      f (tup [tup [unary before.length,unary (4^depth),unary (3*7^v),unary (cczDistillationNodes depth),unary rootIndex,tup P.roster],
        encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
        encOpt (state.map fun s =>
          let place := targetCCZRootPlacement P hDepth first s
          let orig := targetCCZRootOrigin P hDepth first s hDigits
          tup [tup (targetRetainedPackets place orig s),tup (List.ofFn fun r => (orig r).code)]) := by
  obtain ⟨members,hMembers,hm⟩ := nativeCCZNodeMembers_polytime
  obtain ⟨placed,hPlaced,hp⟩ := cczRetainedRosterRows_polytime
  obtain ⟨origins,hOrigins,ho⟩ := cczAuxKeyIds_polytime retainedChoice
  obtain ⟨physical,hPhysical,hPhysicalAt⟩ := targetRetainedPackets_polytime
  obtain ⟨removeFlag,hRemoveFlag,hDrop⟩ := dropLeadingBit_polytime
  let nodes := argument (3 : Fin 6)
  let last := sub nodes (constant 1)
  let index := add (mul (argument (4 : Fin 6)) nodes) last
  let job := add (add (argument (0 : Fin 6)) (constant 14)) (mul (constant 271) last)
  obtain ⟨indices,hIndices,hi⟩ := repack_polytime
    (![fun a : Fin 6 → ℕ => a 4*a 3+(a 3-1),fun a => a 0+14+271*(a 3-1)] : Fin 2 → (Fin 6 → ℕ) → ℕ)
    (by intro j; fin_cases j; exact index; exact job)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let cell (j : Fin 6) := field j ∘ pair 0
  have hCell (j : Fin 6) : PolyTimeComputable (cell j) := (hField j).comp (hPair 0)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  let nfs := [cell 0,cell 1,cell 2,cell 3,cell 4,zero]
  let loc (w : Str) := indices (tup (nfs.map fun fn => fn w))
  have hLoc : PolyTimeComputable loc := by
    apply hIndices.comp
    apply tuple_polytime nfs
    intro fn hf
    simp only [nfs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hCell _ | exact StringTransducers.rewriteBits_polytime [] [] (fun _ => [])
  let addr j := pair j ∘ loc
  have hAddr (j : Fin 2) : PolyTimeComputable (addr j) := (hPair j).comp hLoc
  let selection (w : Str) := members (tup [addr 0 w,pair 1 w])
  have hSelection : PolyTimeComputable selection := hMembers.comp ((hAddr 0).tup2 (hPair 1))
  let ofRows (w : Str) := placed (tup [addr 1 w,cell 2 w,selection w,cell 5 w])
  have hRows : PolyTimeComputable ofRows := by
    apply hPlaced.comp
    apply tuple_polytime [addr 1,cell 2,selection,cell 5]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hAddr _ | exact hCell _ | exact hSelection
  let orig (w : Str) := origins (tup [addr 1 w,cell 1 w,selection w])
  have hOrig : PolyTimeComputable orig := by
    apply hOrigins.comp
    apply tuple_polytime [addr 1,cell 1,selection]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hAddr _ | exact hCell _ | exact hSelection
  let header (w : Str) := tup [cell 2 w,cell 5 w,orig w,ofRows w]
  have hHdr : PolyTimeComputable header := by
    apply tuple_polytime [cell 2,cell 5,orig,ofRows]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hCell _ | exact hOrig | exact hRows
  let stateCode (w : Str) := true :: pair 1 w
  have hStateCode : PolyTimeComputable stateCode := (StringTransducers.prepend_polytime [true]).comp (hPair 1)
  let packets (w : Str) := removeFlag (physical (tup [header w,stateCode w]))
  have hPackets : PolyTimeComputable packets := hRemoveFlag.comp (hPhysical.comp (hHdr.tup2 hStateCode))
  let emit (w : Str) := true :: tup [packets w,orig w]
  have hEmit : PolyTimeComputable emit := (StringTransducers.prepend_polytime [true]).comp (hPackets.tup2 hOrig)
  obtain ⟨f,hf,h⟩ := nativeVerifierStateBind_polytime hEmit
  refine ⟨f,hf,?_⟩
  intro v depth ambient before after P hDepth rootIndex state hd hValid first
  let n := cczDistillationNodes depth
  let root := cczTreeRoot hDepth
  let a : Fin 6 → Str := ![unary before.length,unary (4^depth),unary (3*7^v),unary n,unary rootIndex,tup P.roster]
  let c := tup (List.ofFn a)
  change f (tup [c,encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) = _
  rw [h]
  cases state with
  | none => rfl
  | some s =>
    let st := s.verifierState
    let b : Fin 2 → Str := ![c,st.code]
    let w := tup (List.ofFn b)
    have hB : pair 1 w = st.code := hP 1 b
    have hA (j : Fin 6) : cell j w = a j := (congrArg (field j) (hP 0 b)).trans (hF j a)
    have hN : 0 < n := by
      change 0 < cczDistillationNodes depth
      unfold cczDistillationNodes
      rw [← cczTreeNodeOrder_length]
      exact List.length_pos_of_mem (cczTreeNodeOrder_mem root)
    have hOrd : (cczTreeNodeOrdinal root).val = n-1 := cczTreeRoot_ordinal hDepth
    let nodeBase := CCZGlobalPreparationLayout.firstNodeJob before root
    let node := first+(cczTreeNodeOrdinal root).val
    have hNodeBase : nodeBase = before.length+14+271*(n-1) := by
      unfold nodeBase CCZGlobalPreparationLayout.firstNodeJob cczNodeRosterBase
      rw [hOrd,CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
      rfl
    have hLoc' : loc w = tup [unary node,unary nodeBase] := by
      change indices (tup [cell 0 w,cell 1 w,cell 2 w,cell 3 w,cell 4 w,zero w]) = _
      have hZero : zero w = [] := by simp [zero,StringTransducers.rewriteBits]
      rw [hA,hA,hA,hA,hA,hZero]
      have hInput : tup [a 0,a 1,a 2,a 3,a 4,[]] = input (![before.length,4^depth,3*7^v,n,rootIndex,0]) := rfl
      rw [hInput,hi]
      change tup [unary (rootIndex*n+(n-1)),unary (before.length+14+271*(n-1))] =
        tup [unary (first+(cczTreeNodeOrdinal root).val),unary nodeBase]
      rw [hOrd,hNodeBase]
    have hAddr' (j : Fin 2) : addr j w = (![unary node,unary nodeBase] : Fin 2 → Str) j :=
      (congrArg (pair j) hLoc').trans (hP j ![unary node,unary nodeBase])
    obtain ⟨hPad,hCtrl,hDigits⟩ := hValid s (by simp)
    have hCtrl' : 42*(node+1) ≤ st.controls.length := by
      change 42*(first+(cczTreeNodeOrdinal root).val+1) ≤ s.controls.length
      rw [hOrd,show first+(n-1)+1 = (rootIndex+1)*n by
        change rootIndex*n+(n-1)+1 = (rootIndex+1)*n
        rw [Nat.add_mul,Nat.one_mul]; omega]
      exact hCtrl
    let member := cczStateMembers (depth := depth) first st
    have hSelection' : selection w = cczPublicMemberWord (member root) := by
      change members (tup [addr 0 w,pair 1 w]) = _
      rw [show addr 0 w = unary node from hAddr' 0,hB]
      exact hm _ _ hCtrl' hDigits
    let place := targetCCZRootPlacement P hDepth first s
    let origin := targetCCZRootOrigin P hDepth first s hd
    have hRows' : ofRows w = packetRows place := by
      change placed (tup [addr 1 w,cell 2 w,selection w,cell 5 w]) = _
      rw [show addr 1 w = unary nodeBase from hAddr' 1,show cell 2 w = unary (3*7^v) from hA 2,
        show cell 5 w = tup P.roster from hA 5,hSelection']
      exact hp (P.nodeRoster root) root member P.place (P.nodeRoster_wire root)
    have hOrig' : orig w = tup (List.ofFn fun r => (origin r).code) := by
      change origins (tup [addr 1 w,cell 1 w,selection w]) = _
      rw [show addr 1 w = unary nodeBase from hAddr' 1,show cell 1 w = unary (4^depth) from hA 1,hSelection',ho]
      apply congrArg tup
      apply congrArg List.ofFn
      funext r
      change (cczUseAuxKeyId nodeBase depth ((retainedChoice r).selected (member root))).code =
        (P.originalPacketKey (root.retainedPacket member r) hd).code
      rw [P.originalPacketKey_code,retainedChoice_selected]
      rfl
    have hPackets' : packets w = tup (targetRetainedPackets place origin s) := by
      change removeFlag (physical (tup [tup [cell 2 w,cell 5 w,orig w,ofRows w],true :: pair 1 w])) = _
      rw [hA,hA,hOrig',hRows',hB]
      change removeFlag (physical (tup [tup [unary (3*7^v),tup P.roster,tup (List.ofFn fun r => (origin r).code),packetRows place],
        encOpt ((some s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))])) = _
      rw [hPhysicalAt place origin (some s) (by
        intro q hq
        exact Option.mem_some_iff.mp hq ▸ hPad)]
      exact hDrop true _
    change true :: tup [packets w,orig w] = _
    rw [hPackets',hOrig']
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZSharedReadout


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ NativeEvalProgram

/-- Serialized raw readout bits and ordered physical packet words uniquely
determine one another, without removing any private masks. -/
def nativeRawPacketEquiv (v count : ℕ) : Qubits (count*(3*7^v)) ≃ (Fin count → Report v) where
  toFun := nativeRawPacket
  invFun := fun raw j =>
    let p := (finProdFinEquiv : Fin count × Fin (3*7^v) ≃ Fin (count*(3*7^v))).symm j
    decide (raw p.1 (finProdFinEquiv.symm p.2) = 1)
  left_inv := by
    intro raw
    funext j
    let e := (finProdFinEquiv : Fin count × Fin (3*7^v) ≃ Fin (count*(3*7^v)))
    let p := e.symm j
    change decide (((raw (e (p.1,finProdFinEquiv (finProdFinEquiv.symm p.2)))).toNat : ZMod 2) = 1) = raw j
    rw [Equiv.apply_symm_apply,show e p = j from e.apply_symm_apply j]
    exact (by decide : ∀ b : Bool, decide ((b.toNat : ZMod 2) = 1) = b) _
  right_inv := by
    intro raw
    funext i p
    let e := (finProdFinEquiv : Fin count × Fin (3*7^v) ≃ Fin (count*(3*7^v)))
    change ((decide (raw (e.symm (e (i,finProdFinEquiv p))).1
      (finProdFinEquiv.symm (e.symm (e (i,finProdFinEquiv p))).2) = 1)).toNat : ZMod 2) = raw i p
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (by decide : ∀ b : ZMod 2, ((decide (b = 1)).toNat : ZMod 2) = b) _

/-- Evaluation of one ordered physical report agrees with its complete
public padded reply, using the exact native width. -/
theorem evalReport_isPadded {reports count : ℕ} (E : EvalCircuit) (hw : E.outW.length = count) (hCount : count ≤ reports)
    (x : Qubits E.N) : evalReport E reports x = paddedOutcome hCount (evalReport E count x) := by
  funext j
  change ((E.outW[j.val]?).map x).getD false =
    if h : j.val < count then evalReport E count x ⟨j.val,h⟩ else false
  by_cases h : j.val < count
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h,List.getElem?_eq_none (hw.trans_le (Nat.le_of_not_gt h))]
    rfl

/-- One actual target CCZ command, supplied with a padded reply of the
original grouped readout, realizes the shared local projector on the
same original core and all untouched reference coordinates. -/
theorem targetCCZSharedReadout_eq_local {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (s : Fin 10)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (hCount : (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (ψ : QState ambient) :
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (targetCCZReadPlacement split tracks selected s place)
    let reply := paddedOutcome hCount ((nativeRawPacketEquiv v (cczUseReadWord s).length).symm (raw s))
    ∀ (hGates : E.circ.flatten.length ≤ gates),
      sharedEvalCoreStep ψ (⟨E,le_rfl,hGates,reply⟩ : SharedEvalRecord ambient gates reports) =
        nativeLocalUseProjected split tracks selected 0 raw s (targetCCZLocalBankPlace place) ψ := by
  classical
  intro E reply hGates
  let n := (cczUseReadWord s).length*(3*7^v)
  let bankPlace := targetCCZLocalBankPlace place
  let F := nativeLocalUseEval split tracks selected 0 s bankPlace
  have hEval : F = E := targetCCZLocalBank_eval place split tracks selected s
  have hWidth : E.outW.length = n := (packetCliffordEval_sizes _ _ _).2
  funext x
  trans (if evalReport E reports x = reply then runLayered E.circ ψ x else 0)
  · exact sharedEvalCoreStep_fullWidth E hGates reply ψ x
  rw [evalReport_isPadded E hWidth hCount x]
  change (if paddedOutcome hCount (evalReport E n x) = paddedOutcome hCount ((nativeRawPacketEquiv v _).symm (raw s)) then
    runLayered E.circ ψ x else 0) = _
  let he := nativeRawPacketEquiv v (cczUseReadWord s).length
  have hRaw : evalReport E n x = he.symm (raw s) ↔ ∀ r, nativeRawPacket (evalReport E n x) r = raw s r := by
    constructor
    · intro h r
      exact congrFun ((congrArg he h).trans (he.apply_symm_apply (raw s))) r
    · intro h
      apply he.injective
      exact (funext h).trans (he.apply_symm_apply (raw s)).symm
  have hGuard : (paddedOutcome hCount (evalReport E n x) = paddedOutcome hCount (he.symm (raw s))) ↔
      ∀ r, nativeRawPacket (evalReport E n x) r = raw s r := (paddedOutcome hCount).injective.eq_iff.trans hRaw
  trans (if ∀ r, nativeRawPacket (evalReport E n x) r = raw s r then runLayered E.circ ψ x else 0)
  · exact if_congr hGuard rfl rfl
  symm
  change (if ∀ r, nativeRawPacket (evalReport F n x) r = raw s r then runLayered F.circ ψ x else 0) = _
  have hReport : evalReport F n x = evalReport E n x :=
    EvalCircuit.evalReport_congr (show F.N = ambient from rfl) (show E.N = ambient from rfl) hEval n x
  have hCircuit : (F.circ : Layered ambient) = (E.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr (show F.N = ambient from rfl) (show E.N = ambient from rfl) hEval)
  rw [hReport,hCircuit]
  rfl

/-- Completed member choices give exactly the same physical read at a cut
as any earlier state agreeing on all choices available at that cut. -/
theorem targetCCZReadPlacement_agrees {v ambient : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (early late : Fin 3 → Bool) (s : Fin 10)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → early g = late g) :
    targetCCZReadPlacement split tracks early s place = targetCCZReadPlacement split tracks late s place := by
  apply Function.Embedding.ext
  intro a
  have h := cczUseReadRole_agrees split tracks (fun _ => early) (fun _ => late) 0 s hKnown a.1
  change place (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => early)
      (cczUseReadRole split tracks 0 s a.1)),a.2) =
    place (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => late)
      (cczUseReadRole split tracks 0 s a.1)),a.2)
  rw [h]

/-- One literal native target read with its full padded report, on the
physical member addresses known at this cut. -/
noncomputable def targetCCZSharedUseRecord {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (s : Fin 10) : SharedEvalRecord ambient gates reports :=
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (targetCCZReadPlacement split tracks (member s) s place)
  let reply := paddedOutcome (hCount s) ((nativeRawPacketEquiv v (cczUseReadWord s).length).symm (raw s))
  ⟨E,le_rfl,(packetCliffordEval_sizes _ _ _).1.le.trans (hGates s),reply⟩

/-- Feed the same ten literal padded records through the placed target
wires, resolving each member as it is known at the respective cut. -/
noncomputable def targetCCZSharedUsePrefix {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ : QState ambient) (s : Fin 11) : QState ambient :=
  Fin.induction ψ (fun r φ => sharedEvalCoreStep φ (targetCCZSharedUseRecord place split tracks member raw hCount hGates r)) s

/-- The adaptive physical CCZ prefix is the actual chronological fold
over its complete padded command records, for every starting core state. -/
theorem targetCCZSharedUsePrefix_foldl {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ : QState ambient) (s : Fin 11) :
    targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s =
      ((List.ofFn (targetCCZSharedUseRecord place split tracks member raw hCount hGates)).take s.val).foldl sharedEvalCoreStep ψ := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    let records := List.ofFn (targetCCZSharedUseRecord place split tracks member raw hCount hGates)
    have hs : s.val < records.length := by simpa only [records,List.length_ofFn] using s.isLt
    rw [show List.take s.succ.val records = List.take s.val records ++ [records[s.val]] from List.take_succ_eq_append_getElem hs,
      List.foldl_append]
    change sharedEvalCoreStep (targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s.castSucc)
      (targetCCZSharedUseRecord place split tracks member raw hCount hGates s) = _
    rw [ih]
    exact congrArg (sharedEvalCoreStep _) (List.getElem_ofFn hs).symm

/-- Every original chronological target projector equals the native
local-bank prefix. The reported orders may be chosen adaptively. -/
theorem targetCCZSharedUsePrefix_eq_local {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool) (chosen : Fin 3 → Bool)
    (hKnown : ∀ s g, (cczUseControlCut g).val ≤ s.val → member s g = chosen g)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ : QState ambient) (s : Fin 11) :
    targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s =
      nativeLocalUsePrefix split tracks chosen 0 raw (targetCCZLocalBankPlace place) ψ s := by
  induction s using Fin.induction with
  | zero => rfl
  | succ r ih =>
    unfold targetCCZSharedUsePrefix nativeLocalUsePrefix at ih ⊢
    rw [Fin.induction_succ,Fin.induction_succ,ih]
    have hPlace := targetCCZReadPlacement_agrees place split tracks (member r) chosen r (hKnown r)
    let record (p : Fin (cczUseReadRoleCount r) × Fin (3*7^v) ↪ Fin ambient) : SharedEvalRecord ambient gates reports :=
      ⟨packetCliffordEval (cczUseReadGateWord r) (cczUseReadWord r) p,le_rfl,
        (packetCliffordEval_sizes _ _ _).1.le.trans (hGates r),
        paddedOutcome (hCount r) ((nativeRawPacketEquiv v (cczUseReadWord r).length).symm (raw r))⟩
    change sharedEvalCoreStep _ (record (targetCCZReadPlacement split tracks (member r) r place)) = _
    rw [congrArg record hPlace]
    exact targetCCZSharedReadout_eq_local place split tracks chosen r raw (hCount r) _ _

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetLiveH


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open NativeProgramEncoding TrapCode TriorthogonalCCZ Distillation CCZInjection

/-- Emit the H Bell command on the current live packet and the first
original H-resource endpoint. The second endpoint is never read here. -/
theorem targetHadamardLiveCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} lam C (i : Fin (compiledTargetWord lam C).length)
      (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient)
      (key first : Pad (Positions v)) (second : Str) (gates reports : ℕ)
      (live : List Str) (hLive : q.val < live.length),
      (compiledTargetWord lam C)[i] = .h q →
      live[q.val] = targetLivePacket (fun j => place (0,j)) key →
      2*(3*7^v) ≤ gates → 2*(3*7^v) ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary (3*7^v),
        tup [tup [commonInput lam C,unary i.val],tup live],
        tup [targetLivePacket (fun j => place (1,j)) first,second]]) =
        evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl := by
  obtain ⟨lookup,hLookup,hl⟩ := targetHadamardLiveLookup_polytime
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadProgram_polytime 1
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let current := pair 0 ∘ pair 1 ∘ lookup ∘ field 4
  have hCurrent : PolyTimeComputable current := (hPair 0).comp ((hPair 1).comp (hLookup.comp (hField 4)))
  let first := pair 0 ∘ pair 0 ∘ field 5
  have hFirst : PolyTimeComputable first := (hPair 0).comp ((hPair 0).comp (hField 5))
  let rows (w : Str) := tup [current w,first w]
  let fs := [field 0,field 1,field 2,rows,field 3]
  refine ⟨fun w => bell (tup (fs.map fun fn => fn w)),hBell.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hCurrent.tup2 hFirst
  intro v ambient lam C i q place key firstKey second gates reports live hLive hInstr hAt hGates hReports
  let req := tup [tup [commonInput lam C,unary i.val],tup live]
  let firstRow := targetLivePacket (fun j => place (1,j)) firstKey
  let a : Fin 6 → Str := ![unary ambient,unary gates,unary reports,unary (3*7^v),req,tup [firstRow,second]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 6) : field j w = a j := hF j a
  let addresses (r : Fin 2) := wireList (List.ofFn fun j => place (r,j))
  have hCurrent' : current w = addresses 0 := by
    change pair 0 (pair 1 (lookup (field 4 w))) = _
    rw [show field 4 w = req from hA 4,hl lam C i q live hLive hInstr,hAt]
    exact (congrArg (pair 0) (hP 1 ![unary q.val,targetLivePacket (fun j => place (0,j)) key])).trans
      (hP 0 ![addresses 0,nativePacketKey key])
  have hFirst' : first w = addresses 1 := by
    change pair 0 (pair 0 (field 5 w)) = _
    rw [show field 5 w = tup [firstRow,second] from hA 5]
    exact (congrArg (pair 0) (hP 0 ![firstRow,second])).trans (hP 0 ![addresses 1,nativePacketKey firstKey])
  have hRows : rows w = packetRows place := by
    change tup [current w,first w] = _
    rw [hCurrent',hFirst']
    rfl
  change bell (tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w]) = _
  rw [hA,hA,hA,hRows,hA]
  exact hb place gates reports (by simpa using hGates) (by simpa using hReports)

/-- Authenticate the clipped H Bell report with the current live key
and the untouched resource keys. On success the surviving endpoint and
its corrected pad replace the packet in the same logical slot. -/
theorem targetHadamardLiveReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} lam C (i : Fin (compiledTargetWord lam C).length)
      (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
      (data first second : Fin (3*7^v) → Fin ambient) (π : Equiv.Perm (Positions v))
      (input firstKey secondKey : Pad (Positions v)) (live : List Str) (raw : Str) (hLive : q.val < live.length),
      (compiledTargetWord lam C)[i] = .h q →
      live[q.val] = targetLivePacket data input →
      f (tup [tup [commonInput lam C,unary i.val],tup live,unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),
        tup [targetLivePacket first firstKey,targetLivePacket second secondKey],raw]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π input firstKey (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)).map
            fun b => tup (live.set q.val (targetLivePacket second (absorbLogicalFrame π secondKey b.1 b.2))))
        else [false] := by
  obtain ⟨lookup,hLookup,hl⟩ := targetHadamardLiveLookup_polytime
  obtain ⟨advance,hAdvance,ha⟩ := targetHadamardAdvance_polytime
  obtain ⟨guard,hGuard,hg⟩ := nativeAuthenticatedReplyGuard_polytime 2
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let selected (w : Str) := lookup (tup [field 0 w,field 1 w])
  have hSelected : PolyTimeComputable selected := hLookup.comp ((hField 0).tup2 (hField 1))
  let liveKey := pair 1 ∘ pair 1 ∘ selected
  let ordinal := pair 0 ∘ selected
  let firstKey := pair 1 ∘ pair 0 ∘ field 4
  let secondKey := pair 1 ∘ pair 1 ∘ field 4
  let secondAddress := pair 0 ∘ pair 1 ∘ field 4
  have hLiveKey : PolyTimeComputable liveKey := (hPair 1).comp ((hPair 1).comp hSelected)
  have hOrdinal : PolyTimeComputable ordinal := (hPair 0).comp hSelected
  have hFirstKey : PolyTimeComputable firstKey := (hPair 1).comp ((hPair 0).comp (hField 4))
  have hSecondKey : PolyTimeComputable secondKey := (hPair 1).comp ((hPair 1).comp (hField 4))
  have hSecondAddress : PolyTimeComputable secondAddress := (hPair 0).comp ((hPair 1).comp (hField 4))
  let nativeKeys (w : Str) := tup [liveKey w,firstKey w]
  have hNativeKeys : PolyTimeComputable nativeKeys := hLiveKey.tup2 hFirstKey
  let frame := [field 2,field 3,nativeKeys,secondKey,field 5]
  let reply (w : Str) := tup (frame.map fun f => f w)
  have hReply : PolyTimeComputable reply := by
    apply tuple_polytime frame
    intro f hf
    simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hNativeKeys | exact hSecondKey
  let args := [reply,field 1,ordinal,secondAddress]
  let updated (w : Str) := advance (tup (args.map fun f => f w))
  have hUpdated : PolyTimeComputable updated := by
    apply hAdvance.comp
    apply tuple_polytime args
    intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hReply | exact hOrdinal | exact hSecondAddress
  let controls := [field 2,field 5,updated]
  refine ⟨fun w => guard (tup (controls.map fun fn => fn w)),hGuard.comp (tuple_polytime controls ?_),?_⟩
  · intro f hf
    simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact hUpdated
  intro v ambient lam C i q data first second π input k₁ k₂ live raw hLive hInstr hAt
  let req := tup [commonInput lam C,unary i.val]
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let x₁ := targetLivePacket first k₁
  let x₂ := targetLivePacket second k₂
  let address₂ := wireList (List.ofFn second)
  let a : Fin 6 → Str := ![req,tup live,unary (7^v),perm,tup [x₁,x₂],raw]
  let w := tup (List.ofFn a)
  have hA (j : Fin 6) : field j w = a j := hF j a
  have hSelected' : selected w = tup [unary q.val,targetLivePacket data input] := by
    change lookup (tup [field 0 w,field 1 w]) = _
    rw [show field 0 w = req from hA 0,show field 1 w = tup live from hA 1,hl lam C i q live hLive hInstr,hAt]
  have hLiveKey' : liveKey w = nativePacketKey input := by
    change pair 1 (pair 1 (selected w)) = _
    rw [hSelected']
    exact (congrArg (pair 1) (hP 1 ![unary q.val,targetLivePacket data input])).trans
      (hP 1 ![wireList (List.ofFn data),nativePacketKey input])
  have hOrd' : ordinal w = unary q.val := (congrArg (pair 0) hSelected').trans
    (hP 0 ![unary q.val,targetLivePacket data input])
  have hFirst' : firstKey w = nativePacketKey k₁ := by
    change pair 1 (pair 0 (field 4 w)) = _
    rw [show field 4 w = tup [x₁,x₂] from hA 4]
    exact (congrArg (pair 1) (hP 0 ![x₁,x₂])).trans (hP 1 ![wireList (List.ofFn first),nativePacketKey k₁])
  have hSecond' : secondKey w = nativePacketKey k₂ := by
    change pair 1 (pair 1 (field 4 w)) = _
    rw [show field 4 w = tup [x₁,x₂] from hA 4]
    exact (congrArg (pair 1) (hP 1 ![x₁,x₂])).trans (hP 1 ![address₂,nativePacketKey k₂])
  have hAddress₂ : secondAddress w = address₂ := by
    change pair 0 (pair 1 (field 4 w)) = _
    rw [show field 4 w = tup [x₁,x₂] from hA 4]
    exact (congrArg (pair 0) (hP 1 ![x₁,x₂])).trans (hP 0 ![address₂,nativePacketKey k₂])
  let n := 2*(3*7^v)
  change guard (tup [field 2 w,field 5 w,updated w]) = _
  rw [show field 2 w = unary (7^v) from hA 2,show field 5 w = raw from hA 5,hg]
  by_cases hSize : n ≤ raw.length
  · rw [if_pos hSize,if_pos hSize]
    let report (j : Fin n) := raw.getD j.val false
    have hRaw : List.ofFn report ++ raw.drop n = raw := nativeReply_take_ofFn raw n hSize
    have hRequest : reply w = tup [unary (7^v),perm,nativePacketKeys ![input,k₁],nativePacketKey k₂,raw] := by
      change tup [field 2 w,field 3 w,tup [liveKey w,firstKey w],secondKey w,field 5 w] = _
      rw [hA,hA,hLiveKey',hFirst',hSecond',hA]
      rfl
    change advance (tup [reply w,field 1 w,ordinal w,secondAddress w]) = _
    rw [hRequest,show field 1 w = tup live from hA 1,hOrd',hAddress₂]
    have ht := ha π input k₁ k₂ report (raw.drop n) live q.val address₂ hLive
    rw [hRaw] at ht
    exact ht
  · rw [if_neg hSize,if_neg hSize]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPreparedTable


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open Distillation

noncomputable section

/-- The initial packet at every realified work wire comes from the
corresponding zero job in the unchanged public preparation roster. -/
theorem targetInitialRosterJob (lam : ℕ) (C : TargetCircuit)
    (i : Fin (ambientWidth C.n (targetTicketBits lam C))) :
    (protocolPreparationJobs lam C)[i.val]? = some .zero := by
  unfold protocolPreparationJobs preparationJobs
  rw [List.getElem?_append_left (by simp [i.isLt])]
  simp [i.isLt]

/-- Initialize all live target wire records in physical wire order,
including the realification and ticket work wires. -/
theorem targetInitialLiveRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan} (lam : ℕ) (C : TargetCircuit)
      (L : Fin (ambientWidth C.n (targetTicketBits lam C)) → PreparationLeafPlacement .zero v base ambient sourceRounds plans)
      (keys roster : List Str) (height : ℕ)
      (hLeaf : ∀ i, 0 < (L i).selected.length),
      (∀ i, 4^height ≤ (L i).selected.length) →
      (∀ i (j : Fin (L i).selected.length), mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
        ((L i).copyIndex j).val 0+PreparationTreeKind.zero.resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      (∀ i, roster[i.val]? = some (distillationKeyRecords ((L i).distillationBank keys))) →
      f (tup [tup [unary (3*7^v),unary (4^height),tup roster],unary (ambientWidth C.n (targetTicketBits lam C))]) =
        tup (List.ofFn fun i => targetPreparedPacketRecord (L i) keys height (hLeaf i) ⟨0,by decide⟩) := by
  obtain ⟨packet,hPacket,h⟩ := targetPreparedPacket_polytime .zero
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose header hHeader hH using (fun j : Fin 3 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let fs := [header 0 ∘ pair 0,header 1 ∘ pair 0,pair 1,zero,header 2 ∘ pair 0]
  let args (w : Str) := tup (fs.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hZero | exact hPair _ | exact (hHeader _).comp (hPair 0)
  let row := selfDelim ∘ packet ∘ args
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hPacket.comp hArgs)
  obtain ⟨f,hf,hr⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨f,hf,?_⟩
  intro v base ambient sourceRounds plans lam C L keys roster height hLeaf hFit hWidths hDigits hRoster
  let hdr := tup [unary (3*7^v),unary (4^height),tup roster]
  let n := ambientWidth C.n (targetTicketBits lam C)
  let records (i : Fin n) := targetPreparedPacketRecord (L i) keys height (hLeaf i) ⟨0,by decide⟩
  change f (tup [hdr,unary n]) = tup (List.ofFn records)
  rw [hr]
  have hAt (i : Fin n) : row (tup [hdr,unary i.val]) = selfDelim (records i) := by
    let w := tup [hdr,unary i.val]
    have hHead : pair 0 w = hdr := hP 0 ![hdr,unary i.val]
    have hOrdinal : pair 1 w = unary i.val := hP 1 ![hdr,unary i.val]
    have hB (j : Fin 3) : header j hdr = (![unary (3*7^v),unary (4^height),tup roster] : Fin 3 → Str) j :=
      hH j ![unary (3*7^v),unary (4^height),tup roster]
    have hEmpty : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    have hi : i.val < roster.length := List.getElem?_eq_some_iff.mp (hRoster i) |>.choose
    have hAtRoster := (List.getElem?_eq_some_iff.mp (hRoster i)).choose_spec
    change selfDelim (packet (tup [header 0 (pair 0 w),header 1 (pair 0 w),pair 1 w,zero w,header 2 (pair 0 w)])) = _
    rw [hHead,hOrdinal,hEmpty,hB,hB,hB]
    exact congrArg selfDelim (h (L i) keys roster height i.val ⟨0,by decide⟩ hi
      (hLeaf i) (hFit i) (hWidths i) hDigits hAtRoster)
  change (List.range n).flatMap (fun i => row (tup [hdr,unary i])) = (List.ofFn records).flatMap selfDelim
  have hRange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp only [List.getElem_range,List.getElem_map,List.getElem_finRange]
      rfl
  rw [hRange, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => hAt i)

/-- Extract both retained H-resource endpoints for a literal H
instruction. The first endpoint is read together with the current live
packet. The second endpoint becomes the new live packet if that read passes. -/
theorem targetHadamardPreparedPackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
      (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
      (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
      (keys roster : List Str) (height : ℕ) (hLeaf : 0 < L.selected.length),
      (compiledTargetWord lam C)[i] = .h wire →
      4^height ≤ L.selected.length →
      (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
        (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)) →
      f (tup [commonInput lam C,unary i.val,unary (3*7^v),unary (4^height),tup roster]) =
        tup (List.ofFn (targetPreparedPacketRecord L keys height hLeaf)) := by
  obtain ⟨packet,hPacket,h⟩ := targetPreparedPacket_polytime .hadamard
  obtain ⟨schedule,hSchedule,hs⟩ := targetHadamardSchedule_polytime
  obtain ⟨job,hJob,hj⟩ := tupField_polytime (1 : Fin 2)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let ordinal (w : Str) := job (schedule (tup [field 0 w,field 1 w]))
  have hOrdinal : PolyTimeComputable ordinal := hJob.comp (hSchedule.comp ((hField 0).tup2 (hField 1)))
  let rowCode (r : Fin PreparationTreeKind.hadamard.logicalWires) :=
    StringTransducers.rewriteBits (unary r.val) [] (fun _ => [])
  let fs (r : Fin PreparationTreeKind.hadamard.logicalWires) := [field 2,field 3,ordinal,rowCode r,field 4]
  let row (r : Fin PreparationTreeKind.hadamard.logicalWires) (w : Str) := packet (tup ((fs r).map fun f => f w))
  have hRow (r : Fin PreparationTreeKind.hadamard.logicalWires) : PolyTimeComputable (row r) := by
    apply hPacket.comp
    apply tuple_polytime (fs r)
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hOrdinal | exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup ((List.ofFn row).map fun f => f w),tuple_polytime (List.ofFn row) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hRow r
  intro v base ambient sourceRounds plans lam C i q L keys roster height hLeaf hInstruction hFit hWidths hDigits hRoster
  let a : Fin 5 → Str := ![commonInput lam C,unary i.val,unary (3*7^v),unary (4^height),tup roster]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  let index := targetInstructionRosterBase lam C i.val
  have ho : ordinal w = unary index := by
    change job (schedule (tup [field 0 w,field 1 w])) = _
    rw [hA,hA]
    exact (congrArg job (hs lam C i q hInstruction)).trans (hj ![unary q.val,unary index])
  have hAt (r : Fin PreparationTreeKind.hadamard.logicalWires) :
      row r w = targetPreparedPacketRecord L keys height hLeaf r := by
    have hr : rowCode r w = unary r.val := by simp [rowCode,StringTransducers.rewriteBits]
    have hi : index < roster.length := (List.getElem?_eq_some_iff.mp hRoster).choose
    have hAtRoster := (List.getElem?_eq_some_iff.mp hRoster).choose_spec
    change packet (tup [field 2 w,field 3 w,ordinal w,rowCode r w,field 4 w]) = _
    rw [hA,hA,ho,hr,hA]
    exact h L keys roster height index r hi hLeaf hFit hWidths hDigits hAtRoster
  change tup ((List.ofFn row).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

end
end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZLiveGeometry


set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000

namespace QSampVerif

open QAlgorithms.Complexity TriorthogonalCCZ TrapCode

theorem targetCCZRootJob_after {v depth : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth) (r : Fin 3) (j : Fin (3*7^v)) :
    before.length+cczEvaluationJobs.length ≤
      (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j)).1.val := by
  change before.length+cczEvaluationJobs.length ≤
    (cczGlobalAuxJob before after (cczTreeRoot hDepth)
      (cczPreparedAuxPacketEquiv (CCZNodeAuxPacket.retained (member (cczTreeRoot hDepth)) r))).val
  rw [cczGlobalAuxJob_val,cczNodeRosterBase]
  omega

/-- The retained magic triple of the active CCZ tree is physically
separate from each earlier logical data packet and from the new jobs. -/
noncomputable def targetCCZPreparedIncoming {v depth logical : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) :
    Fin 6 × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after) := by
  let magic := ((cczRetainedPacket (cczTreeRoot hDepth) member).prodMap (Function.Embedding.refl _)).trans
    (⟨cczTreePreparedAddress v depth before after,cczTreePreparedAddress_injective v depth before after⟩ :
      CCZTreePacket depth × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after))
  let data := (operands.prodMap (Function.Embedding.refl _)).trans live.place
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let entry (p : (Fin 3 ⊕ Fin 3) × Fin (3*7^v)) :=
    match p.1 with
    | .inl r => magic (r,p.2)
    | .inr r => data (r,p.2)
  have hInj : Function.Injective entry := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    cases r with
    | inl r =>
      cases s with
      | inl s =>
        have he := magic.injective h
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst he))
          (congrArg (fun q : Fin 3 × Fin (3*7^v) => q.2) he)
      | inr s =>
        have hm := targetCCZRootJob_after (v := v) (before := before) (after := after) hDepth member r j
        have hd := live.earlier (operands s) k
        have he := congrArg (fun q : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => q.1.val) h
        change (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j)).1.val =
          (live.place (operands s,k)).1.val at he
        omega
    | inr r =>
      cases s with
      | inl s =>
        have hm := targetCCZRootJob_after (v := v) (before := before) (after := after) hDepth member s k
        have hd := live.earlier (operands r) j
        have he := congrArg (fun q : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => q.1.val) h
        change (live.place (operands r,j)).1.val =
          (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member s,k)).1.val at he
        omega
      | inr s =>
        have he := data.injective h
        exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst he))
          (congrArg (fun q : Fin 3 × Fin (3*7^v) => q.2) he)
  exact (E.symm.toEmbedding.prodMap (Function.Embedding.refl _)).trans ⟨entry,hInj⟩

theorem targetCCZPreparedIncoming_magic {v depth logical : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (r : Fin 3) (j : Fin (3*7^v)) :
    targetCCZPreparedIncoming hDepth member live operands ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inl r),j) =
      cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j) := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (E (Sum.inl r)) with
    | .inl k => cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member k,j)
    | .inr k => live.place (operands k,j)) = _
  rw [Equiv.symm_apply_apply]

theorem targetCCZPreparedIncoming_data {v depth logical : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (r : Fin 3) (j : Fin (3*7^v)) :
    targetCCZPreparedIncoming hDepth member live operands ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r),j) =
      live.place (operands r,j) := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (E (Sum.inr r)) with
    | .inl k => cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member k,j)
    | .inr k => live.place (operands k,j)) = _
  rw [Equiv.symm_apply_apply]

theorem targetCCZPreparedIncoming_separate {v depth logical : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (q : Fin 6 × Fin (3*7^v)) (p : TargetCCZAuxPacket) :
    (targetCCZPreparedIncoming hDepth member live operands q).1.val ≠ before.length+p.jobOffset := by
  rcases q with ⟨r,j⟩
  obtain ⟨s,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective r
  cases s with
  | inl s =>
    rw [targetCCZPreparedIncoming_magic]
    have hMagic := targetCCZRootJob_after (v := v) (before := before) (after := after) hDepth member s j
    have hFresh : p.jobOffset < cczEvaluationJobs.length := (List.getElem?_eq_some_iff.mp p.rosterKind).choose
    omega
  | inr s =>
    rw [targetCCZPreparedIncoming_data]
    have hData := live.earlier (operands s) j
    omega


/-- The current data packet chart and the original retained magic chart
give the exact combined geometry required by native target CCZ replay. -/
theorem targetCCZLiveGeometry_exists {v depth logical ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (first : ℕ) (state : NativeCCZKeyState v)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) (dataKeys : Fin logical → Pad (Positions v)) :
    let globalPlace := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let magic := targetCCZRootPlacement P hDepth first state
    let magicKey := state.live magic (targetCCZRootOrigin P hDepth first state hDigits)
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    let inRows (r : Fin 6) := match E.symm r with
      | .inl r => targetLivePacket (fun j => magic (r,j)) (magicKey r)
      | .inr r => targetLivePacket (fun j => globalPlace (live.place (operands r,j))) (dataKeys (operands r))
    ∃ (R : TargetCCZAuxiliaryBank v before.length depth P.roster) (G : TargetCCZInjectionGeometry R inRows ambient),
       (∀ r j, G.place (.inl (E (.inl r)),j) = magic (r,j)) ∧
       (∀ r j, G.place (.inl (E (.inr r)),j) = globalPlace (live.place (operands r,j))) ∧
       ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j) := by
  intro globalPlace magic magicKey E inRows
  let member := cczStateMembers (depth := depth) first state.verifierState
  let addr := targetCCZPreparedIncoming hDepth member live operands
  let keys (r : Fin 6) := Sum.elim magicKey (dataKeys ∘ operands) (E.symm r)
  have hAt (r : Fin 6) : targetLivePacket (fun j => globalPlace (addr (r,j))) (keys r) = inRows r := by
    obtain ⟨q,rfl⟩ := E.surjective r
    cases q with
    | inl q =>
      change targetLivePacket (fun j => globalPlace (addr (E (.inl q),j))) (Sum.elim magicKey (dataKeys ∘ operands) (E.symm (E (.inl q)))) =
        (match E.symm (E (.inl q)) with
          | .inl r => targetLivePacket (fun j => magic (r,j)) (magicKey r)
          | .inr r => targetLivePacket (fun j => globalPlace (live.place (operands r,j))) (dataKeys (operands r)))
      rw [Equiv.symm_apply_apply]
      apply congrArg (fun f => targetLivePacket f (magicKey q))
      funext j
      change globalPlace (targetCCZPreparedIncoming hDepth member live operands (E (.inl q),j)) = _
      rw [targetCCZPreparedIncoming_magic]
      rfl
    | inr q =>
      change targetLivePacket (fun j => globalPlace (addr (E (.inr q),j))) (Sum.elim magicKey (dataKeys ∘ operands) (E.symm (E (.inr q)))) =
        (match E.symm (E (.inr q)) with
          | .inl r => targetLivePacket (fun j => magic (r,j)) (magicKey r)
          | .inr r => targetLivePacket (fun j => globalPlace (live.place (operands r,j))) (dataKeys (operands r)))
      rw [Equiv.symm_apply_apply]
      apply congrArg (fun f => targetLivePacket f (dataKeys (operands q)))
      funext j
      change globalPlace (targetCCZPreparedIncoming hDepth member live operands (E (.inr q),j)) = _
      rw [targetCCZPreparedIncoming_data]
  obtain ⟨R,G,hi,hFresh⟩ := P.targetInjectionGeometry_exists hDigits addr
    (targetCCZPreparedIncoming_separate hDepth member live operands) keys
  let fixed : TargetCCZInjectionGeometry R inRows ambient :=
    { place := G.place
      initialKey := G.initialKey
      recordAt := fun p => by
        rw [← funext hAt]
        exact G.recordAt p }
  refine ⟨R,fixed,?_,?_,hFresh⟩
  · intro r j
    change G.place (.inl (E (.inl r)),j) = _
    rw [hi,targetCCZPreparedIncoming_magic]
    rfl
  · intro r j
    change G.place (.inl (E (.inr r)),j) = _
    rw [hi,targetCCZPreparedIncoming_data]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZPaddedDecode


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

/-- A raw prefix containing whole packet rows has the same ordered bit
coordinates as those rows in the full padded evaluator reply. -/
theorem nativeRawPacket_paddedPrefix {v count leading reports : ℕ} (hWidth : count*(3*7^v) ≤ reports)
    (hPrefix : leading ≤ count) (words : Fin count → Report v) (i : Fin leading) :
    let raw := List.ofFn (paddedOutcome hWidth ((nativeRawPacketEquiv v count).symm words))
    nativeRawPacket (reports := leading) (fun j => raw.getD j.val false) i = words (Fin.castLE hPrefix i) := by
  intro raw
  let bits := (nativeRawPacketEquiv v count).symm words
  have he : nativeRawPacket bits (Fin.castLE hPrefix i) = words (Fin.castLE hPrefix i) :=
    congrFun ((nativeRawPacketEquiv v count).apply_symm_apply words) _
  rw [← he]
  funext p
  let j : Fin (leading*(3*7^v)) := finProdFinEquiv (i,finProdFinEquiv p)
  let k : Fin (count*(3*7^v)) := finProdFinEquiv (Fin.castLE hPrefix i,finProdFinEquiv p)
  have hIndex : j.val = k.val := rfl
  change ((raw.getD j.val false).toNat : ZMod 2) = ((bits k).toNat : ZMod 2)
  have hFit : j.val < raw.length := by rw [hIndex]; simpa only [raw,List.length_ofFn] using k.isLt.trans_le hWidth
  rw [List.getD_eq_getElem _ _ hFit]
  simp only [raw,List.getElem_ofFn]
  change ((if h : j.val < count*(3*7^v) then bits ⟨j.val,h⟩ else false).toNat : ZMod 2) = _
  have hNative : j.val < count*(3*7^v) := hIndex.trans_lt k.isLt
  rw [dif_pos hNative]
  exact congrArg (fun b : Bool => (b.toNat : ZMod 2)) (congrArg bits (Fin.ext hIndex))

/-- The actual literal grouping of a native CCZ use preserves every
original strict Bell, controlled Bell, and direct raw report. -/
theorem targetCCZPaddedDecode_original {v reports : ℕ} (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports) :
    let padded (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let words := useBankRawRecord raw
    (∀ g : Fin 4, nativeBellRawPair (pairs := 1) (fun j => (padded (cczUseOpenHadamard g)).getD j.val false) 0 = words.1 g) ∧
    (∀ g : Fin 3, ∀ j : Fin 8, nativeBellRawPair (pairs := 8) (fun a => (padded (cczUseControlCut g)).getD a.val false) j = words.2.1 g j) ∧
    (∀ g : Fin 3, nativeRawPacket (reports := 1) (fun a => (padded (![1,5,7] g)).getD a.val false) 0 = words.2.2 g) := by
  intro padded words
  constructor
  · intro g
    fin_cases g <;> unfold nativeBellRawPair <;> apply Prod.ext
    all_goals exact nativeRawPacket_paddedPrefix (hCount _) (by decide) (raw _) _
  constructor
  · intro g j
    fin_cases g <;> unfold nativeBellRawPair <;> apply Prod.ext
    all_goals exact nativeRawPacket_paddedPrefix (hCount _) (by decide) (raw _) _
  · intro g
    fin_cases g <;> exact nativeRawPacket_paddedPrefix (hCount _) (by decide) (raw _) _

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetLiveReplay


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- A complete logical gate consumes the previous live table. Once a
read check rejects, subsequent instructions keep the rejected state. -/
def targetLiveAdvance (advance : Bool → Str → Str → Option Str) (state : Option Str)
    (instruction : Bool × Str) : Option Str :=
  state.bind (advance instruction.1 instruction.2)

/-- Replay records carry the operation code, its literal feedback payload,
and storage for the next live table. Code zero installs the initial table. -/
def targetLiveReplayRecord (capacity operation : ℕ) (payload : Str) : Str :=
  tup [unary operation,payload,unary capacity]

def targetLiveReplayRecords (capacity : ℕ) (seed : Str) (instructions : List (Bool × Str)) : List Str :=
  targetLiveReplayRecord capacity 0 seed :: instructions.map fun ⟨ccz,payload⟩ =>
    targetLiveReplayRecord capacity (if ccz then 2 else 1) payload

private theorem cvqcPrivate22_targetLiveReplayRecord_capacity (cap operation : ℕ) (payload : Str) :
    cap ≤ (targetLiveReplayRecord cap operation payload).length := by
  simp only [targetLiveReplayRecord,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append,selfDelim_length,unary,List.length_replicate]
  omega

private theorem cvqcPrivate22_liveReplayStep_polytime {advance : Bool → Str → Str → Option Str}
    (hStep : ∀ tag : Bool, ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      (∀ cap seed old, f (tup [targetLiveReplayRecord cap 0 seed,old]) = encOpt (some seed)) ∧
      (∀ cap (tag : Bool) payload state,
        f (tup [targetLiveReplayRecord cap (if tag then 2 else 1) payload,encOpt state]) =
          encOpt (targetLiveAdvance advance state (tag,payload))) := by
  choose step hPPT hS using hStep
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨tail,hTail,ht⟩ := dropLeadingBit_polytime
  let mark (w : Str) := unary (w.head?.getD false).toNat
  let markOne (st : Option Bool) (b : Bool) := st.or (some b)
  have hMark : PolyTimeComputable mark := by
    have hh (w : Str) (acc : Option Bool) : w.foldl markOne acc = acc.or w.head? := by
      induction w generalizing acc with
      | nil => cases acc <;> rfl
      | cons b w ih => rw [List.foldl_cons,ih]; cases acc <;> rfl
    have hEq : (fun w : Str => unary ((w.foldl markOne none).getD false).toNat) = mark := by
      funext w
      rw [hh]
      rfl
    exact hEq ▸ FiniteStateReadout.polytime markOne (fun v => unary (v.getD false).toNat) none
  let op := field 0 ∘ pair 0
  let payload := field 1 ∘ pair 0
  have hOp : PolyTimeComputable op := (hField 0).comp (hPair 0)
  have hPayload : PolyTimeComputable payload := (hField 1).comp (hPair 0)
  let seed (w : Str) := true :: payload w
  have hSeed : PolyTimeComputable seed := (StringTransducers.prepend_polytime [true]).comp hPayload
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept (tag : Bool) (w : Str) := step tag (tup [payload w,tail (pair 1 w)])
  have hAccept (tag : Bool) : PolyTimeComputable (accept tag) :=
    (hPPT tag).comp (hPayload.tup2 (hTail.comp (hPair 1)))
  let guarded (tag : Bool) (w : Str) := lookup (tup [mark (pair 1 w),tup [reject w,accept tag w]])
  have hGuarded (tag : Bool) : PolyTimeComputable (guarded tag) := hLookup.comp
    ((hMark.comp (hPair 1)).tup2 (hReject.tup2 (hAccept tag)))
  let cases := [seed,guarded false,guarded true]
  have hCases : PolyTimeComputable (fun w => tup (cases.map fun f => f w)) := by
    apply tuple_polytime cases
    intro f hf
    simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hSeed
    · exact hGuarded false
    · exact hGuarded true
  refine ⟨fun w => lookup (tup [op w,tup (cases.map fun f => f w)]),hLookup.comp (hOp.tup2 hCases),?_,?_⟩
  · intro cap s old
    let r := targetLiveReplayRecord cap 0 s
    let w := tup [r,old]
    have hOp' : op w = unary 0 := (congrArg (field 0) (hP 0 ![r,old])).trans (hF 0 ![unary 0,s,unary cap])
    have hSeed' : seed w = encOpt (some s) := congrArg (fun p => true::p)
      ((congrArg (field 1) (hP 0 ![r,old])).trans (hF 1 ![unary 0,s,unary cap]))
    change lookup (tup [op w,tup [seed w,guarded false w,guarded true w]]) = _
    rw [hOp',hl _ 0 (by simp)]
    exact hSeed'
  · intro cap tag p state
    let k := if tag then 2 else 1
    let r := targetLiveReplayRecord cap k p
    let w := tup [r,encOpt state]
    have hOp' : op w = unary k :=
      (congrArg (field 0) (hP 0 ![r,encOpt state])).trans (hF 0 ![unary k,p,unary cap])
    have hPayload' : payload w = p :=
      (congrArg (field 1) (hP 0 ![r,encOpt state])).trans (hF 1 ![unary k,p,unary cap])
    have hState : pair 1 w = encOpt state := hP 1 ![r,encOpt state]
    have hGuard : guarded tag w = encOpt (targetLiveAdvance advance state (tag,p)) := by
      change lookup (tup [mark (pair 1 w),tup [reject w,accept tag w]]) = _
      rw [hState]
      cases state with
      | none =>
        change lookup (tup [unary 0,tup [reject w,accept tag w]]) = [false]
        rw [hl _ 0 (by simp)]
        simp [reject,StringTransducers.rewriteBits]
      | some s =>
        change lookup (tup [unary 1,tup [reject w,accept tag w]]) = _
        rw [hl _ 1 (by simp)]
        change step tag (tup [payload w,tail (pair 1 w)]) = _
        rw [hState,hPayload',encOpt,ht]
        exact hS tag p s
    change lookup (tup [op w,tup [seed w,guarded false w,guarded true w]]) = _
    rw [hOp']
    cases tag with
    | false =>
      change lookup (tup [unary 1,tup [seed w,guarded false w,guarded true w]]) = _
      rw [hl _ 1 (by simp)]
      exact hGuard
    | true =>
      change lookup (tup [unary 2,tup [seed w,guarded false w,guarded true w]]) = _
      rw [hl _ 2 (by simp)]
      exact hGuard

/-- Replay the actual accepted live packet table through a chronological
sequence of checked H and CCZ gate responses. The supplied width covers
initialization and every successful intermediate live table. -/
theorem targetLiveReplay_polytime {advance : Bool → Str → Str → Option Str}
    (hStep : ∀ tag : Bool, ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (cap : ℕ) (seed : Str) (instructions : List (Bool × Str)),
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some seed))).length ≤ cap) →
        f (tup (targetLiveReplayRecords cap seed instructions)) =
          encOpt (instructions.foldl (targetLiveAdvance advance) (some seed)) := by
  obtain ⟨step,hStep',hSeed,hChange⟩ := cvqcPrivate22_liveReplayStep_polytime hStep
  let run (state record : Str) := step (tup [record,state])
  let appendRecord (cap : ℕ) (i : Bool × Str) := targetLiveReplayRecord cap (if i.1 then 2 else 1) i.2
  have hRest (cap : ℕ) (rest : List (Bool × Str)) (state : Option Str) :
      (rest.map (appendRecord cap)).foldl run (encOpt state) =
        encOpt (rest.foldl (targetLiveAdvance advance) state) := by
    induction rest generalizing state with
    | nil => rfl
    | cons i tail ih =>
      have hOne : run (encOpt state) (appendRecord cap i) = encOpt (targetLiveAdvance advance state i) :=
        hChange cap i.1 i.2 state
      simp only [List.map_cons,List.foldl_cons,hOne,ih]
  have hAll (cap : ℕ) (seed : Str) (rest : List (Bool × Str)) :
      (targetLiveReplayRecords cap seed rest).foldl run [] =
        encOpt (rest.foldl (targetLiveAdvance advance) (some seed)) := by
    change (rest.map (appendRecord cap)).foldl run (step (tup [targetLiveReplayRecord cap 0 seed,[]])) = _
    rw [hSeed]
    exact hRest cap rest (some seed)
  let D := {d : ℕ × Str × List (Bool × Str) //
    ∀ pre : List (Bool × Str), pre <+: d.2.2 →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some d.2.1))).length ≤ d.1}
  let records (d : D) := targetLiveReplayRecords d.val.1 d.val.2.1 d.val.2.2
  have hSpace (d : D) (i : ℕ) (_ : i ≤ (records d).length) :
      (((records d).take i).foldl run []).length ≤
        (Polynomial.X : Polynomial ℕ).eval (tup (records d)).length := by
    rw [Polynomial.eval_X]
    cases i with
    | zero => simp
    | succ i =>
      obtain ⟨⟨cap,seed,rest⟩,hCap⟩ := d
      change (((targetLiveReplayRecord cap 0 seed :: rest.map (appendRecord cap)).take (i+1)).foldl run []).length ≤ _
      rw [List.take_succ_cons,← List.map_take]
      change ((targetLiveReplayRecords cap seed (rest.take i)).foldl run []).length ≤ _
      rw [hAll]
      have hInput : cap ≤ (tup (targetLiveReplayRecords cap seed rest)).length := by
        have hCap' := cvqcPrivate22_targetLiveReplayRecord_capacity cap 0 seed
        change cap ≤ (selfDelim (targetLiveReplayRecord cap 0 seed) ++ tup (rest.map (appendRecord cap))).length
        rw [List.length_append,selfDelim_length]
        omega
      exact (hCap (rest.take i) ⟨rest.drop i,List.take_append_drop i rest⟩).trans hInput
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.boundedFoldl_polytime hStep' records
    (Polynomial.X : Polynomial ℕ) hSpace
  refine ⟨f,hf,?_⟩
  intro cap seed instructions hCap
  exact (h ⟨(cap,seed,instructions),hCap⟩).trans (hAll cap seed instructions)

end QSampVerif

end


