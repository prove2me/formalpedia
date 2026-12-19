-- Prove2me | Definitions.hex_be.hex_63.Def_CVQC_TargetCircuit_3e7c6d6bbd
-- name    : CVQC_TargetCircuit_3e7c6d6bbd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:11:26.331509+00:00
-- url     : https://prove2.me/theorems/be63d950-5652-5245-a79a-74770896b11c
-- title:
--   Target Suffix Schedule
-- statement:
--   - **Target Suffix Schedule.** Number of shared Eval rounds through the target suffix. The source, MBQC, and disclosure rounds precede this shared Eval clock.
--   - **Target CCZ Transcript.** Construct the literal, clipped records for a target CCZ replay, including the physical incoming key seed.
--   - **Target CCZ Authenticated Replay.** Replay every completed clipped reply of a target CCZ with the actual native authenticated updates. The state returned for the next command or final output carries exact physical Pauli masks and control cells.
--   - **Target CCZ Bank Keys.** The typed pad on one original operand or auxiliary packet of a target CCZ. Its current physical slot takes precedence over its accepted roster key.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetSuffixSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSuffixSchedule.lean), [Lem_QSampVerif_ProtocolTargetCCZTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZTranscript.lean), [Lem_QSampVerif_ProtocolTargetCCZAuthenticatedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZAuthenticatedReplay.lean), [Lem_QSampVerif_ProtocolTargetCCZBankKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZBankKeys.lean), [Lem_QSampVerif_ProtocolTargetCCZOriginalPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZOriginalPads.lean), [Lem_QSampVerif_ProtocolTargetHadamardTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHadamardTranscript.lean), [Lem_QSampVerif_ProtocolTargetCCZFutureKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZFutureKeys.lean), [Lem_QSampVerif_ProtocolTargetCCZHonestCuts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHonestCuts.lean), [Lem_QSampVerif_ProtocolTargetCCZWorkingKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZWorkingKeys.lean), [Lem_QSampVerif_ProtocolTargetHadamardPauli](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHadamardPauli.lean), [Lem_QSampVerif_ProtocolTargetCCZAdaptiveKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZAdaptiveKeys.lean), [Lem_QSampVerif_ProtocolTargetCCZKeyTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZKeyTrajectory.lean), [Lem_QSampVerif_ProtocolTargetOriginalPadTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalPadTape.lean), [Lem_QSampVerif_ProtocolTargetCCZHadamardKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHadamardKeys.lean), [Lem_QSampVerif_ProtocolTargetPadAcceptance](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPadAcceptance.lean), [Lem_QSampVerif_ProtocolTargetRuntimePair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetRuntimePair.lean), [Lem_QSampVerif_ProtocolTargetTerminalTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalTranscript.lean), [Lem_QSampVerif_ProtocolTargetViewCallbacks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetViewCallbacks.lean), [Lem_QSampVerif_ProtocolTargetCCZControlledKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZControlledKeys.lean), [Lem_QSampVerif_ProtocolTargetCCZDirectKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZDirectKeys.lean), [Lem_QSampVerif_ProtocolTargetCompleteCCZPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCompleteCCZPads.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSuffixSchedule.lean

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
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_b7.hex_86.Def_CVQC_TargetCircuit_e12906e8ac
import Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_29.hex_be.Def_CVQC_CCZ_327d912a8b
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
import Definitions.hex_3c.hex_c5.Def_CVQC_TargetCircuit_c63114bac8
import Definitions.hex_67.hex_73.Def_CVQC_QuantumCircuits_0e2eed3029
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_af.hex_9e.Def_CVQC_CCZ_045fc34999


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Number of shared Eval rounds through the target suffix. The source,
MBQC, and disclosure rounds precede this shared Eval clock. -/
def protocolThroughTargetRounds (lam : ℕ) (C : TargetCircuit) : ℕ :=
  protocolThroughCCZRounds lam C+(targetReadRounds lam C).length

/-- The shared Eval horizon through the final Z read. -/
theorem protocolThroughTargetRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolThroughTargetRounds lam C) := by
  obtain ⟨start,hStart,hs⟩ := protocolThroughCCZRounds_polytime
  obtain ⟨suffix,hSuffix,ht⟩ := targetReadRoundCount_polytime
  refine ⟨fun w => start w ++ suffix w,hStart.append hSuffix,?_⟩
  intro lam C
  change start (commonInput lam C) ++ suffix (commonInput lam C) = _
  rw [hs,ht]
  exact (List.replicate_add _ _ true).symm

/-- An index in the shared Eval clock selects the same stage as its
relative target suffix index. -/
theorem protocolTargetReadRoundAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (targetReadRounds lam C).length),
      f (tup [commonInput lam C,unary (protocolThroughCCZRounds lam C+i.val)]) =
        (targetReadRounds lam C)[i].code := by
  obtain ⟨start,hStart,hs⟩ := protocolThroughCCZRounds_polytime
  obtain ⟨select,hSelect,h⟩ := targetReadRoundAt_polytime
  obtain ⟨subtract,hSubtract,hSub⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let index (w : Str) := subtract (tup [pair 1 w,start (pair 0 w)])
  have hIndex : PolyTimeComputable index := hSubtract.comp ((hPair 1).tup2 (hStart.comp (hPair 0)))
  refine ⟨fun w => select (tup [pair 0 w,index w]),hSelect.comp ((hPair 0).tup2 hIndex),?_⟩
  intro lam C i
  let x := commonInput lam C
  let base := protocolThroughCCZRounds lam C
  let w := tup [x,unary (base+i.val)]
  have hx : pair 0 w = x := hP 0 ![x,unary (base+i.val)]
  have hi : pair 1 w = unary (base+i.val) := hP 1 ![x,unary (base+i.val)]
  have hIndex' : index w = unary i.val := by
    change subtract (tup [pair 1 w,start (pair 0 w)]) = _
    rw [hi,hx,show start x = unary base from hs lam C]
    have ht := hSub ![base+i.val,base]
    change subtract (tup [unary (base+i.val),unary base]) = unary (base+i.val-base) at ht
    simpa only [Nat.add_sub_cancel_left] using ht
  change select (tup [pair 0 w,index w]) = _
  rw [hx,hIndex']
  exact h lam C i

namespace TargetReadRound

/-- The common callback arguments retain the original instruction or
output index and the chronological native stage. -/
def callbackInput (round : TargetReadRound) (context : Str) : Str :=
  match round with
  | .hadamard i | .terminalZ i => tup [unary i,unary 0,context]
  | .ccz i stage => tup [unary i,unary stage.val,context]

def dispatch (hadamard ccz read : Str → Str) (round : TargetReadRound) (context : Str) : Str :=
  match round with
  | .hadamard _ => hadamard (round.callbackInput context)
  | .ccz .. => ccz (round.callbackInput context)
  | .terminalZ _ => read (round.callbackInput context)

/-- The callback dispatcher exposes the same literal stage descriptor to
public commands or private transcript replay. -/
theorem dispatch_polytime {hadamard ccz read : Str → Str} (hH : PolyTimeComputable hadamard)
    (hC : PolyTimeComputable ccz) (hZ : PolyTimeComputable read) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ round context, f (tup [round.code,context]) = dispatch hadamard ccz read round context := by
  obtain ⟨select,hSelect,hs⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let value (j : Fin 3) := field j ∘ pair 0
  have hValue (j : Fin 3) : PolyTimeComputable (value j) := (hField j).comp (hPair 0)
  let args (w : Str) := tup [value 1 w,value 2 w,pair 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [value 1,value 2,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hValue _ | exact hPair _
  let table (w : Str) := tup [hadamard (args w),ccz (args w),read (args w)]
  have hTable : PolyTimeComputable table := by
    apply tuple_polytime [hadamard ∘ args,ccz ∘ args,read ∘ args]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hH.comp hArgs | exact hC.comp hArgs | exact hZ.comp hArgs
  refine ⟨fun w => select (tup [value 0 w,table w]),hSelect.comp ((hValue 0).tup2 hTable),?_⟩
  have hEval (code : Fin 3 → Str) (context : Str) :
      let w := tup [tup (List.ofFn code),context]
      value 0 w = code 0 ∧ args w = tup [code 1,code 2,context] := by
    intro w
    have hw : pair 0 w = tup (List.ofFn code) := hP 0 ![tup (List.ofFn code),context]
    have ht : pair 1 w = context := hP 1 ![tup (List.ofFn code),context]
    have hv (j : Fin 3) : value j w = code j := (congrArg (field j) hw).trans (hF j code)
    exact ⟨hv 0,by change tup [value 1 w,value 2 w,pair 1 w] = _; rw [hv,hv,ht]⟩
  intro round context
  let w := tup [round.code,context]
  change select (tup [value 0 w,tup [hadamard (args w),ccz (args w),read (args w)]]) = _
  cases round with
  | hadamard i =>
    have h' := hEval ![unary 0,unary i,unary 0] context
    rw [show value 0 w = unary 0 from h'.1,show args w = tup [unary i,unary 0,context] from h'.2,hs _ 0 (by simp)]
    rfl
  | ccz i stage =>
    have h' := hEval ![unary 1,unary i,unary stage.val] context
    rw [show value 0 w = unary 1 from h'.1,show args w = tup [unary i,unary stage.val,context] from h'.2,hs _ 1 (by simp)]
    rfl
  | terminalZ i =>
    have h' := hEval ![unary 2,unary i,unary 0] context
    rw [show value 0 w = unary 2 from h'.1,show args w = tup [unary i,unary 0,context] from h'.2,hs _ 2 (by simp)]
    rfl

end TargetReadRound

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZTranscript


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode

private theorem cvqcPrivate2_const_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Construct the literal, clipped records for a target CCZ replay,
including the physical incoming key seed. -/
theorem targetCCZTranscriptRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
      (i : Fin (compiledTargetWord lam C).length) (horizon : Fin 11) (context : Str)
      (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6),
      let x := commonInput lam C
      let first := prefixStart+targetReadGateStart lam C i.val
      let initState := (targetCCZInitialKeyState place keys).verifierState
      let space := nativeCCZReplayCapacity ambient 1 (3*7^v)
      f (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
        tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart]) =
        tup (verifierReplayTranscript first horizon.val (cczReplaySeedState space initState)
          (cczReplayContext space false context) (V.msgBound x) tr) := by
  obtain ⟨records,hRecords,hRecordsAt⟩ := verifierReplayTranscriptAt_polytime
  obtain ⟨gateStart,hGateStart,hg⟩ := targetReadGateStart_polytime
  obtain ⟨capacity,hCapacity,hCap⟩ := nativeCCZReplayCapacity_polytime
  obtain ⟨init,hInit,hi⟩ := targetCCZInitialKeyState_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let publicInput := common ∘ field 0
  have hPublicInput : PolyTimeComputable publicInput := hCommon.comp (hField 0)
  let startAt (w : Str) := field 7 w ++ gateStart (tup [publicInput w,field 1 w])
  have hStartAt : PolyTimeComputable startAt := (hField 7).append (hGateStart.comp (hPublicInput.tup2 (hField 1)))
  let capFS := [field 3,(fun _ : Str => unary 1),field 4]
  let cap (w : Str) := capacity (tup (capFS.map fun f => f w))
  have hCapPPT : PolyTimeComputable cap := by
    apply hCapacity.comp
    apply tuple_polytime capFS
    intro f hf
    simp only [capFS,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact cvqcPrivate2_const_polytime _
  let initial (w : Str) := init (tup [field 3 w,field 5 w])
  have hInitial : PolyTimeComputable initial := hInit.comp ((hField 3).tup2 (hField 5))
  let seedCtx (w : Str) := tup [unary 1,initial w,cap w]
  have hSeedCtx : PolyTimeComputable seedCtx := by
    apply tuple_polytime [(fun _ => unary 1),initial,cap]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact cvqcPrivate2_const_polytime _
    · exact hInitial
    · exact hCapPPT
  let seed (w : Str) := tup [seedCtx w,unary 0,[]]
  have hSeed : PolyTimeComputable seed := by
    apply tuple_polytime [seedCtx,(fun _ => unary 0),(fun _ => [])]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hSeedCtx | exact cvqcPrivate2_const_polytime _
  let active (w : Str) := tup [unary 0,field 6 w,cap w]
  have hActive : PolyTimeComputable active := by
    apply tuple_polytime [(fun _ => unary 0),field 6,cap]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact cvqcPrivate2_const_polytime _
    · exact hField _
    · exact hCapPPT
  let reqFields := [field 0,startAt,field 2,seed,active]
  let req (w : Str) := tup (reqFields.map fun f => f w)
  have hReq : PolyTimeComputable req := by
    apply tuple_polytime reqFields
    intro f hf
    simp only [reqFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hStartAt | exact hSeed | exact hActive
  refine ⟨records ∘ req,hRecords.comp hReq,?_⟩
  intro v ambient V lam C tape tr prefixStart i horizon context place keys x first initState space
  let width := 3*7^v
  let view := V.view x tape tr
  let incoming := tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r))
  let a : Fin 8 → Str := ![view,unary i.val,unary horizon.val,unary ambient,unary width,incoming,context,unary prefixStart]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  let clipped := tup (tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)])
  have hPublic : publicInput w = x := (congrArg common (hA 0)).trans (hc ![x,tape,clipped])
  have hAt : startAt w = unary first := by
    change field 7 w ++ gateStart (tup [publicInput w,field 1 w]) = _
    rw [hPublic,show field 1 w = unary i.val from hA 1,
      show field 7 w = unary prefixStart from hA 7,
      show gateStart (tup [x,unary i.val]) = unary (targetReadGateStart lam C i.val) from hg lam C _ i.isLt.le]
    exact (List.replicate_add _ _ true).symm
  have hSpace : cap w = unary space := by
    change capacity (tup [field 3 w,unary 1,field 4 w]) = _
    rw [hA,hA]
    exact hCap ambient 1 width
  have hInitState : initial w = initState.code := by
    change init (tup [field 3 w,field 5 w]) = _
    rw [hA,hA]
    exact hi place keys
  have hSeed' : seed w = cczReplaySeedState space initState := by
    change tup [tup [unary 1,initial w,cap w],unary 0,[]] = _
    rw [hInitState,hSpace]
    rfl
  have hActive' : active w = cczReplayContext space false context := by
    change tup [unary 0,field 6 w,cap w] = _
    rw [hA 6,hSpace]
    rfl
  change records (tup [field 0 w,startAt w,field 2 w,seed w,active w]) = _
  rw [show field 0 w = view from hA 0,hAt,show field 2 w = unary horizon.val from hA 2,hSeed',hActive',
    hRecordsAt V x tape tr first horizon.val (cczReplaySeedState space initState) (cczReplayContext space false context)]

/-- Replay the completed cuts of the literal target CCZ invocation from
its seeded physical pad store. The same machine serves the command at a
partial cut and the feedback after all ten native reads. -/
theorem targetCCZTranscriptReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
        (i : Fin (compiledTargetWord lam C).length) (horizon : Fin 11) (context : Str)
        (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6)
        (valid : NativeCCZVerifierState → Prop)
        (advance : ℕ → Str → NativeCCZVerifierState → Option NativeCCZVerifierState),
        let initial := (targetCCZInitialKeyState place keys).verifierState
        valid initial →
        (∀ r raw s, s.Fits ambient 1 (3*7^v) → valid s →
          ∀ s' ∈ advance r raw s, s'.Fits ambient 1 (3*7^v) ∧ valid s') →
        (∀ r raw s, s.Fits ambient 1 (3*7^v) → valid s →
          machine (tup [verifierReplayRecord context r raw,s.code]) = encOpt ((advance r raw s).map NativeCCZVerifierState.code)) →
        let x := commonInput lam C
        let start := prefixStart+targetReadGateStart lam C i.val
        let completed := List.range (min (tr.length-start) horizon.val)
        let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
        let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some initial)
        f (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
          tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart]) =
          encOpt (state.map NativeCCZVerifierState.code) := by
  obtain ⟨replay,hReplay,hr⟩ := nativeCCZSeededChronologicalReplay_polytime hMachine
  obtain ⟨records,hRecords,hRecordsAt⟩ := targetCCZTranscriptRecords_polytime
  refine ⟨replay ∘ records,hReplay.comp hRecords,?_⟩
  intro v ambient V lam C tape tr prefixStart i horizon context place keys valid advance initState hValid hFit hMachineAt x first completed raw state
  change replay (records (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
    tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart])) = _
  rw [hRecordsAt V lam C tape tr prefixStart i horizon context place keys]
  exact hr valid initState (targetCCZInitialKeyState_fits place keys) hValid hFit hMachineAt first horizon.val (V.msgBound x) tr

/-- Keep the actual Pauli masks in the semantic trajectory throughout
replay. The verifier runs the same serialized TM2 computation. -/
theorem targetCCZTypedTranscriptReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
        (i : Fin (compiledTargetWord lam C).length) (horizon : Fin 11) (context : Str)
        (place : Fin 6 × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v 6)
        (valid : NativeCCZKeyState v → Prop)
        (advance : ℕ → Str → NativeCCZKeyState v → Option (NativeCCZKeyState v)),
        let initial := targetCCZInitialKeyState place keys
        valid initial →
        (∀ r raw s, s.verifierState.Fits ambient 1 (3*7^v) → valid s →
          ∀ s' ∈ advance r raw s, s'.verifierState.Fits ambient 1 (3*7^v) ∧ valid s') →
        (∀ r raw s, s.verifierState.Fits ambient 1 (3*7^v) → valid s →
          machine (tup [verifierReplayRecord context r raw,s.verifierState.code]) =
            encOpt ((advance r raw s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))) →
        let x := commonInput lam C
        let start := prefixStart+targetReadGateStart lam C i.val
        let completed := List.range (min (tr.length-start) horizon.val)
        let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
        let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some initial)
        f (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
          tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart]) =
          encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨replay,hReplay,hr⟩ := nativeCCZSeededMappedChronologicalReplay_polytime hMachine
  obtain ⟨records,hRecords,hRecordsAt⟩ := targetCCZTranscriptRecords_polytime
  refine ⟨replay ∘ records,hReplay.comp hRecords,?_⟩
  intro v ambient V lam C tape tr prefixStart i horizon context place keys valid advance initState hValid hFit hMachineAt x first completed raw state
  change replay (records (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),
    tup (List.ofFn fun r => targetLivePacket (fun j => place (r,j)) (keys r)),context,unary prefixStart])) = _
  rw [hRecordsAt V lam C tape tr prefixStart i horizon context place keys]
  exact hr NativeCCZKeyState.verifierState valid initState (targetCCZInitialKeyState_fits place keys)
    hValid hFit hMachineAt first horizon.val (V.msgBound x) tr

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZAuthenticatedReplay


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode

/-- The actual physical incoming placements, in magic-then-data order. -/
def TargetCCZInjectionGeometry.incomingPlace {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) : Fin 6 × Fin (3*7^v) ↪ Fin ambient :=
  ⟨fun r => G.place (.inl r.1,r.2),fun a b h => by
    have he := G.place.injective h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst he))
      (congrArg (fun p : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) => p.2) he)⟩

theorem targetCCZNativeAdvance_valid {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (r : ℕ) (raw : Str) {state next : NativeCCZKeyState v} (hv : state.Valid ambient 1)
    (hn : next ∈ targetCCZNativeAdvance G fallback split tracks π order r raw state) : next.Valid ambient 1 := by
  unfold targetCCZNativeAdvance at hn
  split at hn
  · exact nativeCCZUseAdvance_valid split tracks _ _ π hv raw _ _ _ hn
  · contradiction

/-- Replay every completed clipped reply of a target CCZ with the actual
native authenticated updates. The state returned for the next command
or final output carries exact physical Pauli masks and control cells. -/
theorem targetCCZAuthenticatedReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
        (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
        (keys : RegisterKeys v 6),
        (∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r)) →
        ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ)
          (i : Fin (compiledTargetWord lam C).length) (horizon : Fin 11),
          let x := commonInput lam C
          let context := targetCCZReplayRequestContext (tup [unary (3*7^v),unary (4^height),unary base,tup roster])
            (tup (List.ofFn incoming)) (tup (List.ofFn fun g => (fallback g).code)) (unary (7^v))
            (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
          let start := prefixStart+targetReadGateStart lam C i.val
          let completed := List.range (min (tr.length-start) horizon.val)
          let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
          let advance := targetCCZNativeAdvance G fallback split tracks π order
          let state := completed.foldl (fun s r => s.bind (advance r (raw r)))
            (some (targetCCZInitialKeyState G.incomingPlace keys))
          f (tup [V.view x tape tr,unary i.val,unary horizon.val,unary ambient,unary (3*7^v),tup (List.ofFn incoming),context,unary prefixStart]) =
            encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨machine,hMachine,hm⟩ := targetCCZTypedReplayMachine_polytime split tracks
  obtain ⟨f,hf,hr⟩ := targetCCZTypedTranscriptReplay_polytime hMachine
  refine ⟨f,hf,?_⟩
  intro v base height ambient roster R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i horizon
    x context start completed raw advance state
  have hInitial : (targetCCZInitialKeyState G.incomingPlace keys).Valid ambient 1 :=
    NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys
  have hKeep (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) (_ : s.verifierState.Fits ambient 1 (3*7^v))
      (hv : s.Valid ambient 1) (s' : NativeCCZKeyState v) (hs' : s' ∈ advance r raw s) :
      s'.verifierState.Fits ambient 1 (3*7^v) ∧ s'.Valid ambient 1 := by
    have hValid := targetCCZNativeAdvance_valid G fallback split tracks π order r raw hv hs'
    exact ⟨NativeCCZKeyState.valid_fits hValid,hValid⟩
  have hReply (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) (_ : s.verifierState.Fits ambient 1 (3*7^v))
      (hv : s.Valid ambient 1) : machine (tup [verifierReplayRecord context r raw,s.verifierState.code]) =
        encOpt ((advance r raw s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) :=
    hm R incoming G fallback π order r raw s (by simp [hv.2.1]) hv.2.2 hv.1
  have hEncoding := hr V lam C tape tr prefixStart i horizon context G.incomingPlace keys (fun s => s.Valid ambient 1)
    advance hInitial hKeep hReply
  simpa only [← hIncoming] using hEncoding

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZBankKeys


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ

private abbrev cvqcPrivate4_TargetCCZBankPacket := Fin 6 ⊕ TargetCCZAuxPacket

/-- The typed pad on one original operand or auxiliary packet of a target
CCZ. Its current physical slot takes precedence over its accepted roster key. -/
noncomputable def targetCCZBankKey {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) (p : cvqcPrivate4_TargetCCZBankPacket) : Pad (Positions v) :=
  let o := Sum.elim fallback R.keyOrigin p
  (s.pads[(G.place (p,⟨0,by positivity⟩)).val]?.getD none).getD
    (nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row)

theorem targetCCZOrigin_resolved {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (member : Fin 3 → Bool) (r : CCZUsePacketChoice) :
    targetCCZUseKeyOrigin R fallback member r = Sum.elim fallback R.keyOrigin
      (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) r)) := by
  cases r <;> rfl

/-- The literal read context uses the current chart of just this injection,
including the same adaptive resource selection as its native circuit. -/
theorem targetCCZBankKey_read {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool)
    (stage : Fin 10) (s : NativeCCZKeyState v) (r : Fin (cczUseReadRoleCount stage)) :
    (targetCCZPlacedUse G fallback split tracks member stage).readKeys s r =
      targetCCZBankKey G fallback s (targetCCZLocalBank (nativeLocalUseRole split tracks member 0 stage r)) := by
  rw [targetCCZLocalBank_readRole]
  let key (o : NativeRosterKeyOrigin v roster) := nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  let p := targetCCZReadAddress split tracks member stage r
  let slot := (s.pads[(G.place (p,⟨0,by positivity⟩)).val]?.getD none)
  change slot.getD (key (targetCCZUseKeyOrigin R fallback member (cczUseReadRole split tracks 0 stage r))) =
    slot.getD (key (Sum.elim fallback R.keyOrigin p))
  rw [targetCCZOrigin_resolved]
  rfl

/-- Every write recipient uses its original row and its exact current pad
on the same chart as the measured packets. -/
theorem targetCCZBankKey_write {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool)
    (stage : Fin 10) (s : NativeCCZKeyState v) (r : Fin (cczUseWriteRoleCount stage)) :
    (targetCCZPlacedUse G fallback split tracks member stage).writeKeys s r =
      targetCCZBankKey G fallback s (targetCCZWriteAddress tracks member stage
        (Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r)) := by
  let key (o : NativeRosterKeyOrigin v roster) := nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  let row := Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r
  let p := targetCCZWriteAddress tracks member stage row
  let slot := (s.pads[(G.place (p,⟨0,by positivity⟩)).val]?.getD none)
  change slot.getD (key (targetCCZUseKeyOrigin R fallback member (cczUseUpdateChoices tracks 0 stage)[row])) =
    slot.getD (key (Sum.elim fallback R.keyOrigin p))
  rw [targetCCZOrigin_resolved]
  rfl

private theorem cvqcPrivate4_targetCCZBankKey_writePads {v base height ambient rows : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (select : Fin rows ↪ cvqcPrivate4_TargetCCZBankPacket) (keys : RegisterKeys v rows) :
    let place := (select.prodMap (Function.Embedding.refl _)).trans G.place
    let next := s.writePads (packetKeyAddress place (by positivity)) keys
    (∀ r, targetCCZBankKey G fallback next (select r) = keys r) ∧
    (∀ p ∉ Set.range select, targetCCZBankKey G fallback next p = targetCCZBankKey G fallback s p) := by
  intro place next
  let origin (p : cvqcPrivate4_TargetCCZBankPacket) := Sum.elim fallback R.keyOrigin p
  constructor
  · intro r
    exact s.writePads_live place (origin ∘ select) keys hLen r
  · intro p hp
    let one : Fin 1 ↪ cvqcPrivate4_TargetCCZBankPacket := ⟨fun _ => p,fun _ _ _ => Subsingleton.elim _ _⟩
    let read := (one.prodMap (Function.Embedding.refl _)).trans G.place
    have hAway (r : Fin rows) : packetKeyAddress place (by positivity) r ≠
        packetKeyAddress read (by positivity) 0 := by
      intro h
      have he : G.place (select r,⟨0,by positivity⟩) = G.place (p,⟨0,by positivity⟩) := Fin.ext h
      exact hp ⟨r,congrArg Prod.fst (G.place.injective he)⟩
    exact s.writePads_live_away read (origin ∘ one) place keys hLen 0 hAway

/-- A successful atomic native CCZ patch replaces the selected physical pads
and leaves every other original bank packet's current key intact. -/
theorem targetCCZBankKey_applyPatch {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool)
    (stage : Fin 10) (s next : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (keys : RegisterKeys v (cczUseWriteRoleCount stage))
    (hStep : (targetCCZPlacedUse G fallback split tracks member stage).applyPatch s (some keys) = some next) :
    let select := (finCongr (cczUseWriteRoleCount_eq tracks 0 stage).symm).toEmbedding.trans
      (targetCCZWriteAddress tracks member stage)
    (∀ r, targetCCZBankKey G fallback next (select r) = keys r) ∧
    (∀ p ∉ Set.range select, targetCCZBankKey G fallback next p = targetCCZBankKey G fallback s p) := by
  intro select
  exact (Option.some.inj hStep) ▸ cvqcPrivate4_targetCCZBankKey_writePads G fallback s hLen select keys

/-- The two grouped native CNOT preludes update the same original rows
before strict decoding, using precisely their chronological read keys. -/
theorem targetCCZBankKey_prelude {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool)
    (stage : Fin 10) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) :
    let P := targetCCZPlacedUse G fallback split tracks member stage
    let select := targetCCZReadAddress split tracks member stage
    let keys := runAddressedCnotKeys id (cczUsePreludeKeyWord stage) (targetCCZBankKey G fallback s ∘ select)
    (∀ r, targetCCZBankKey G fallback (P.applyOpening stage s) (select r) = keys r) ∧
    (∀ p ∉ Set.range select, targetCCZBankKey G fallback (P.applyOpening stage s) p = targetCCZBankKey G fallback s p) := by
  intro P select keys
  have he : P.readKeys s = targetCCZBankKey G fallback s ∘ select := by
    funext r
    exact (targetCCZBankKey_read G fallback split tracks member stage s r).trans
      (congrArg (targetCCZBankKey G fallback s) (targetCCZLocalBank_readRole split tracks member stage r))
  unfold NativeCCZPlacedUse.applyOpening
  rw [he]
  exact cvqcPrivate4_targetCCZBankKey_writePads G fallback s hLen select keys

/-- The honest chart starts with the six incoming keys and the original
key of every other packet from the accepted preparation roster. -/
theorem targetCCZBankKey_initial {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (keys : RegisterKeys v 6) (p : cvqcPrivate4_TargetCCZBankPacket) :
    targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) p =
      Sum.elim keys (fun q => let o := R.keyOrigin q
        nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row) p := by
  let input : Fin 6 ↪ cvqcPrivate4_TargetCCZBankPacket := ⟨Sum.inl,Sum.inl_injective⟩
  let initial := NativeCCZKeyState.initial (v := v) ambient 1
  have hLen : initial.pads.length = ambient := List.length_replicate
  have h := cvqcPrivate4_targetCCZBankKey_writePads G fallback initial hLen input keys
  cases p with
  | inl r => exact h.1 r
  | inr q =>
    change targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) (.inr q) = _
    have hAway : Sum.inr q ∉ Set.range input := by rintro ⟨r,he⟩; contradiction
    rw [show targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) (.inr q) =
      targetCCZBankKey G fallback initial (.inr q) from h.2 (.inr q) hAway]
    have hx := (G.place (Sum.inr q,(⟨0,by positivity⟩ : Fin (3*7^v)))).isLt
    simp only [targetCCZBankKey,initial,NativeCCZKeyState.initial,List.getElem?_replicate,if_pos hx,
      Option.getD_some,Option.getD_none,Sum.elim_inr]

/-- The final logical table installs precisely the current bank keys of
the original three surviving wire packets in their ordered output slots. -/
theorem targetCCZBankKey_survivor {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) (r : Fin 3) :
    let member := s.verifierState.member 0 0
    s.live (targetCCZSurvivorPlacement G member)
      (fun r => targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)) r =
        targetCCZBankKey G fallback s (targetCCZSurvivorAddress member r) := by
  intro member
  let key (o : NativeRosterKeyOrigin v roster) := nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  let p := targetCCZSurvivorAddress member r
  let slot := (s.pads[(G.place (p,⟨0,by positivity⟩)).val]?.getD none)
  change slot.getD (key (targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r))) =
    slot.getD (key (Sum.elim fallback R.keyOrigin p))
  rw [targetCCZOrigin_resolved,targetCCZSurvivorChoice_eq]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZOriginalPads


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ CCZInjection Distillation

/-- The logical verifier's fixed slots start with either an actual incoming
packet or a genuine recipient endpoint of the selected resource member. -/
def targetCCZInitialPadSlot (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) :
    UsePadSlot → Fin 6 ⊕ TargetCCZAuxPacket
  | .inl r => .inl r
  | .inr (.inl g) => .inr (.hadamard g 1)
  | .inr (.inr (g,j)) => .inr (.gadget g ((selected g,false,tracks j),1))

/-- Original physical pads for the two eligible resource tracks and their
Hadamard and lower-zero auxiliaries, picked from the accepted target roster. -/
def targetCCZOriginalUsePads {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) : OriginalUsePads v :=
  let pack := (padComponents (Positions v)).symm ∘ key
  (pack ∘ targetCCZInitialPadSlot tracks selected, fun g => pack (.inr (.hadamard g 0)), fun g =>
    { lowerInput := fun j => pack (.inr (.lower g j))
      firstLeft := fun j => pack (.inr (.gadget g ((selected g,true,tracks j),0)))
      firstRight := fun j => pack (.inr (.gadget g ((selected g,true,tracks j),1)))
      secondLeft := fun j => pack (.inr (.gadget g ((selected g,false,tracks j),0))) })

theorem targetCCZOriginalUsePads_keys {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    originalNativeUseKeys (targetCCZOriginalUsePads tracks selected key) = key ∘ targetCCZInitialPadSlot tracks selected := by
  funext p
  exact (padComponents (Positions v)).apply_symm_apply _

theorem targetCCZOriginalUsePads_aux {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    originalNativeUseAux (targetCCZOriginalUsePads tracks selected key) =
      (fun g => key (.inr (.hadamard g 0)),fun g =>
        { lowerInput := fun j => key (.inr (.lower g j))
          firstLeft := fun j => key (.inr (.gadget g ((selected g,true,tracks j),0)))
          firstRight := fun j => key (.inr (.gadget g ((selected g,true,tracks j),1)))
          secondLeft := fun j => key (.inr (.gadget g ((selected g,false,tracks j),0))) }) := by
  refine Prod.ext ?_ ?_
  · funext g
    exact (padComponents (Positions v)).apply_symm_apply _
  · funext g
    apply ControlledUseAuxiliaryPads.ext <;> funext j <;>
      exact (padComponents (Positions v)).apply_symm_apply _

/-- The original selected seed of the honest analytic decoder is supplied
by the literal typed store and the accepted roster fallback at each row. -/
noncomputable def targetCCZSelectedOriginalPads {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (keys : RegisterKeys v 6) : OriginalUsePads v :=
  targetCCZOriginalUsePads tracks selected (targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys))

theorem targetCCZSelectedOriginalPads_incoming {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (keys : RegisterKeys v 6) (r : Fin 6) :
    originalNativeUseKeys (targetCCZSelectedOriginalPads G fallback tracks selected keys) (useWire r) = keys r := by
  unfold targetCCZSelectedOriginalPads
  rw [targetCCZOriginalUsePads_keys]
  exact targetCCZBankKey_initial G fallback keys (.inl r)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHadamardTranscript


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open TrapCode Distillation TriorthogonalCCZ CCZInjection

/-- The completed H callback decodes the literal Bell replies and replaces one data record. -/
def TargetHadamardTranscriptAdvanceSpec (f : Str → Str) : Prop :=
  ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan} (V : ClassicalVerifier) lam C tape
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
    (keys roster live : List Str) (height : ℕ) (hLeaf : 0 < L.selected.length)
    (data : Fin (3*7^v) → Fin ambient) (π : Equiv.Perm (Positions v)) (input : Pad (Positions v))
    (tr : List (Str × Str)) (start : ℕ) (hLive : q.val < live.length)
    (hRound : start+targetReadGateStart lam C i.val < tr.length),
    (compiledTargetWord lam C)[i] = .h q →
    live[q.val] = targetLivePacket data input →
    4^height ≤ L.selected.length →
    (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length) →
    (∀ w ∈ keys, w.length ≤ 2) →
    roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)) →
    let x := commonInput lam C
    let context := tup [V.view x tape tr,unary (7^v),unary (3*7^v),unary (4^height),
      wireList (List.ofFn (flatTrapPermutation π)),tup roster,unary start]
    let raw := (tr[start+targetReadGateStart lam C i.val]'hRound).2.take (V.msgBound x)
    let firstKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
      (L.distillationBank keys) 0 height ⟨0,by decide⟩
    let secondKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
      (L.distillationBank keys) 0 height ⟨1,by decide⟩
    let second := preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩
    f (tup [tup [context,unary i.val],tup live]) =
      if 2*(3*7^v) ≤ raw.length then
        encOpt ((decodeBell v π input firstKey (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)).map
          fun b => tup (live.set q.val (targetLivePacket second (absorbLogicalFrame π secondKey b.1 b.2))))
      else [false]

/-- Replay one H from the original verifier transcript, using its
literal current data packet and both actual prepared H endpoints. -/
theorem targetHadamardTranscriptAdvance_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ TargetHadamardTranscriptAdvanceSpec f := by
  obtain ⟨advance,hAdvance,ha⟩ := targetHadamardLiveReply_polytime
  obtain ⟨prepare,hPrepare,hp⟩ := targetHadamardPreparedPackets_polytime
  obtain ⟨gateStart,hGateStart,hs⟩ := targetReadGateStart_polytime
  obtain ⟨rawReply,hRawReply,hRaw⟩ := verifierClippedReply_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let part (j : Fin 7) := field j ∘ pair 0 ∘ pair 0
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hField j).comp ((hPair 0).comp (hPair 0))
  let x := common ∘ part 0
  have hX : PolyTimeComputable x := hCommon.comp (hPart 0)
  let gate := pair 1 ∘ pair 0
  have hGate : PolyTimeComputable gate := (hPair 1).comp (hPair 0)
  let publicReq (w : Str) := tup [x w,gate w]
  have hPublicReq : PolyTimeComputable publicReq := hX.tup2 hGate
  let absolute (w : Str) := part 6 w ++ gateStart (publicReq w)
  have hAbsolute : PolyTimeComputable absolute := (hPart 6).append (hGateStart.comp hPublicReq)
  let raw (w : Str) := rawReply (tup [part 0 w,absolute w])
  have hRawPPT : PolyTimeComputable raw := hRawReply.comp ((hPart 0).tup2 hAbsolute)
  let prepFields := [x,gate,part 2,part 3,part 5]
  let prepared (w : Str) := prepare (tup (prepFields.map fun f => f w))
  have hPrepared : PolyTimeComputable prepared := by
    apply hPrepare.comp
    apply tuple_polytime prepFields
    intro f hf
    simp only [prepFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hX | exact hGate | exact hPart _
  let fs := [publicReq,pair 1,part 1,part 4,prepared,raw]
  refine ⟨fun w => advance (tup (fs.map fun f => f w)),hAdvance.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPublicReq | exact hPair _ | exact hPart _ | exact hPrepared | exact hRawPPT
  intro v base ambient sourceRounds plans V lam C tape i q L keys roster live height hLeaf data π input tr start hLive hRound
    hInstruction hAt hFit hWidths hDigits hRoster commonInputWord context rawAt k₁ k₂ second
  let view := V.view commonInputWord tape tr
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let b : Fin 7 → Str := ![view,unary (7^v),unary (3*7^v),unary (4^height),perm,tup roster,unary start]
  let request := tup [context,unary i.val]
  let w := tup [request,tup live]
  have hReq : pair 0 w = request := hP 0 ![request,tup live]
  have hPart' (j : Fin 7) : part j w = b j :=
    (congrArg (field j) ((congrArg (pair 0) hReq).trans (hP 0 ![context,unary i.val]))).trans (hF j b)
  let clipped := tup (tr.flatMap fun p => [p.1.take (V.msgBound commonInputWord),p.2.take (V.msgBound commonInputWord)])
  have hX' : x w = commonInputWord := (congrArg common (hPart' 0)).trans (hc ![commonInputWord,tape,clipped])
  have hGate' : gate w = unary i.val := (congrArg (pair 1) hReq).trans (hP 1 ![context,unary i.val])
  have hPublicReq' : publicReq w = tup [commonInputWord,unary i.val] := by
    change tup [x w,gate w] = _
    rw [hX',hGate']
  have hAbsolute' : absolute w = unary (start+targetReadGateStart lam C i.val) := by
    change part 6 w ++ gateStart (publicReq w) = _
    rw [show part 6 w = unary start from hPart' 6,hPublicReq',
      show gateStart (tup [commonInputWord,unary i.val]) = unary (targetReadGateStart lam C i.val) from hs lam C _ i.isLt.le]
    exact (List.replicate_add _ _ true).symm
  have hRaw' : raw w = rawAt := by
    change rawReply (tup [part 0 w,absolute w]) = _
    rw [show part 0 w = view from hPart' 0,hAbsolute']
    exact hRaw V commonInputWord tape tr ⟨_,hRound⟩
  let first := preparationLeafPacket L ⟨0,hLeaf⟩ (⟨0,by decide⟩ : Fin PreparationTreeKind.hadamard.logicalWires)
  have hPrepared' : prepared w = tup [targetLivePacket first k₁,targetLivePacket second k₂] := by
    change prepare (tup [x w,gate w,part 2 w,part 3 w,part 5 w]) = _
    rw [hX',hGate',hPart',hPart',hPart']
    exact hp lam C i q L keys roster height hLeaf hInstruction hFit hWidths hDigits hRoster
  change advance (tup [publicReq w,pair 1 w,part 1 w,part 4 w,prepared w,raw w]) = _
  rw [hPublicReq',show pair 1 w = tup live from hP 1 ![request,tup live],hPart',hPart',hPrepared',hRaw']
  exact ha lam C i q data first second π input k₁ k₂ live rawAt hLive hInstruction hAt

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZFutureKeys


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ

/-- The first cut which may consume or update each original auxiliary
packet is determined by its own preparation job. -/
def TargetCCZAuxPacket.openCut : TargetCCZAuxPacket → Fin 10
  | .hadamard g _ => cczUseOpenHadamard g
  | .gadget g _ => cczUseControlCut g
  | .lower g _ => cczUseControlCut g

private theorem cvqcPrivate7_targetCCZResolved_opened {r : CCZResolvedUsePacket} {s : Fin 10} {p : TargetCCZAuxPacket}
    (h : CCZUseOpened 0 s r) (he : Sum.map id TargetCCZAuxPacket.fromUseAddress r = .inr p) :
    p.openCut.val ≤ s.val := by
  cases h with
  | incoming j => cases he
  | hadamard g e hg =>
    have ep : TargetCCZAuxPacket.fromUseAddress (TargetCCZAuxPacket.hadamard g e).toUseAddress = p :=
      Sum.inr.inj he
    rw [TargetCCZAuxPacket.fromUseAddress_toUseAddress] at ep
    subst p
    exact hg
  | gadget g e hg =>
    have ep : TargetCCZAuxPacket.gadget g e = p := Sum.inr.inj he
    subst p
    exact hg
  | lower g e hg =>
    have ep : TargetCCZAuxPacket.lower g e = p := Sum.inr.inj he
    subst p
    exact hg

/-- Every successful literal CCZ feedback cut leaves the original current
pad of each later unopened auxiliary packet intact. -/
theorem targetCCZBankKey_future {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (cut : Fin 10) (raw : Str) (s q : NativeCCZKeyState v) (hSize : s.pads.length = ambient)
    (p : TargetCCZAuxPacket) (hFuture : cut.val < p.openCut.val)
    (hStep : targetCCZNativeAdvance G fallback split tracks π order cut.val raw s = some q) :
    targetCCZBankKey G fallback q (.inr p) = targetCCZBankKey G fallback s (.inr p) := by
  let member := s.verifierState.member 0 0
  let P := targetCCZPlacedUse G fallback split tracks member cut
  let first : Fin (3*7^v) := ⟨0,by positivity⟩
  let addr := G.place (.inr p,first)
  have hRead (r : Fin (cczUseReadRoleCount cut)) : packetKeyAddress P.read (by positivity) r ≠ addr.val := by
    intro he
    have hEq : G.place (targetCCZReadAddress split tracks member cut r,first) = G.place (.inr p,first) :=
      Fin.ext he
    exact Nat.not_le_of_gt hFuture (cvqcPrivate7_targetCCZResolved_opened
      (cczUseReadRole_opened split tracks (fun _ => member) 0 cut r) (congrArg Prod.fst (G.place.injective hEq)))
  have hWrite (r : Fin (cczUseWriteRoleCount cut)) : packetKeyAddress P.write (by positivity) r ≠ addr.val := by
    intro he
    let k := Fin.cast (cczUseWriteRoleCount_eq tracks 0 cut).symm r
    have hEq : G.place (targetCCZWriteAddress tracks member cut k,first) = G.place (.inr p,first) := Fin.ext he
    exact Nat.not_le_of_gt hFuture (cvqcPrivate7_targetCCZResolved_opened
      (cczUseUpdateRole_opened tracks (fun _ => member) 0 cut k) (congrArg Prod.fst (G.place.injective hEq)))
  unfold targetCCZNativeAdvance at hStep
  rw [dif_pos cut.isLt] at hStep
  have hKeep := nativeCCZUseAdvance_pad_away split tracks π cut P s q raw _ _ _ addr.val hSize addr.isLt hRead hWrite hStep
  unfold targetCCZBankKey
  change (q.pads[addr.val]?.getD none).getD _ = (s.pads[addr.val]?.getD none).getD _
  rw [hKeep]

/-- Before a resource's opening cut, every accepted prefix still sees
its original roster pad, even when earlier members were chosen adaptively. -/
theorem targetCCZReplay_futureKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (raw : ℕ → Str) (keys : RegisterKeys v 6) :
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (raw r))
    ∀ (k : ℕ) (s : NativeCCZKeyState v), (List.range k).foldl advance (some seed) = some s →
      s.Valid ambient 1 ∧ ∀ p : TargetCCZAuxPacket, k ≤ p.openCut.val →
        targetCCZBankKey G fallback s (.inr p) = targetCCZBankKey G fallback seed (.inr p) := by
  intro seed advance k
  induction k with
  | zero =>
    intro s h
    change some seed = some s at h
    rw [← Option.some.inj h]
    exact ⟨NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys, fun _ _ => rfl⟩
  | succ k ih =>
    intro s h
    rw [List.range_succ,List.foldl_append] at h
    cases hBefore : (List.range k).foldl advance (some seed) with
    | none => rw [hBefore] at h; contradiction
    | some q =>
      rw [hBefore] at h
      change targetCCZNativeAdvance G fallback split tracks π order k (raw k) q = some s at h
      have hValid := ih q hBefore
      refine ⟨targetCCZNativeAdvance_valid G fallback split tracks π order k (raw k) hValid.1 (by simp [h]),?_⟩
      intro p hLater
      have hFuture : k < p.openCut.val := hLater
      exact (targetCCZBankKey_future G fallback split tracks π order ⟨k,hFuture.trans p.openCut.isLt⟩
        (raw k) q s hValid.1.1 p hFuture h).trans (hValid.2 p hFuture.le)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestCuts


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

theorem cczHadamardReads (g : Fin 4) : 2 ≤ cczUseReadRoleCount (cczUseOpenHadamard g) := by
  fin_cases g <;> decide

theorem cczDirectReads (g : Fin 3) : 0 < cczUseReadRoleCount (![1,5,7] g) := by
  fin_cases g <;> decide

/-- On a canonical padded Bell reply, the literal target round performs the
original strict H check, then writes the decoded frame on that same fresh
recipient. The first such cut includes its two physical CNOT preludes. -/
theorem targetCCZNativeAdvance_hadamard_padded {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (s : NativeCCZKeyState v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (g : Fin 4) :
    let stage := cczUseOpenHadamard g
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let prepared := if g = 0 then P.applyOpening stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
    let b : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
    let out : Fin (cczUseWriteRoleCount stage) := ⟨0,by fin_cases g <;> decide⟩
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let result := decodeBell v π (P.readKeys prepared a) (P.readKeys prepared b) ((useBankRawRecord raw).1 g)
    targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      P.applyPatch prepared (result.map fun z _ => absorbLogicalFrame π (P.writeKeys prepared out) z.1 z.2) := by
  intro stage P prepared a b out reply result
  have hRaw := (targetCCZPaddedDecode_original raw hCount).1 g
  change nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0 = (useBankRawRecord raw).1 g at hRaw
  have hLen : 2*(3*7^v) ≤ reply.length := by
    have hn : 2 ≤ (cczUseReadWord stage).length := by fin_cases g <;> decide
    exact (Nat.mul_le_mul_right _ hn).trans (by simpa only [reply,List.length_ofFn] using hCount stage)
  have hRun (g : Fin 4) (a b : Fin (cczUseReadRoleCount (cczUseOpenHadamard g)))
      (out : Fin (cczUseWriteRoleCount (cczUseOpenHadamard g))) (ha : a.val = 0) (hb : b.val = 1) (ho : out.val = 0) :
      let stage := cczUseOpenHadamard g
      let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
      let prepared := if g = 0 then P.applyOpening stage s else s
      ∀ input : Str, targetCCZNativeAdvance G fallback split tracks π order stage.val input s =
        P.applyPatch prepared (if 2*(3*7^v) ≤ input.length then
          (decodeBell v π (P.readKeys prepared a) (P.readKeys prepared b)
            (nativeBellRawPair (pairs := 1) (fun j => input.getD j.val false) 0)).map
            (fun z _ => absorbLogicalFrame π (P.writeKeys prepared out) z.1 z.2) else none) := by
    fin_cases g
    all_goals
      have hA : a = ⟨0,by decide⟩ := Fin.ext ha
      have hB : b = ⟨1,by decide⟩ := Fin.ext hb
      have hO : out = ⟨0,by decide⟩ := Fin.ext ho
      subst a
      subst b
      subst out
      intro stage P prepared input
      rfl
  rw [show targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = _ from hRun g a b out rfl rfl rfl reply]
  rw [if_pos hLen,hRaw]

/-- The three literal direct cuts write the decoded private bit and its
one-time masked member bit in the chronological control table. -/
theorem targetCCZNativeAdvance_direct_padded {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (s : NativeCCZKeyState v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (g : Fin 3) :
    let stage : Fin 10 := ![1,5,7] g
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let prepared := if g = 0 then P.applyOpening stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,cczDirectReads g⟩
    let basis : MeasurementBasis := if g = 0 then .x else .z
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let result := basis.decode v π (P.readKeys prepared a) ((useBankRawRecord raw).2.2 g)
    targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      result.map (fun z => prepared.writeControl g.val [z,xor z (order g)]) := by
  intro stage P prepared a basis reply result
  have hRaw := (targetCCZPaddedDecode_original raw hCount).2.2 g
  change nativeRawPacket (reports := 1) (fun j => reply.getD j.val false) 0 = (useBankRawRecord raw).2.2 g at hRaw
  have hLen : 3*7^v ≤ reply.length := by
    have hn : 1 ≤ (cczUseReadWord stage).length := by fin_cases g <;> decide
    simpa only [Nat.one_mul,reply,List.length_ofFn] using (Nat.mul_le_mul_right (3*7^v) hn).trans (hCount stage)
  have hRun (g : Fin 3) (a : Fin (cczUseReadRoleCount (![1,5,7] g))) (ha : a.val = 0) :
      let stage : Fin 10 := ![1,5,7] g
      let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
      let prepared := if g = 0 then P.applyOpening stage s else s
      let basis : MeasurementBasis := if g = 0 then .x else .z
      ∀ input : Str, targetCCZNativeAdvance G fallback split tracks π order stage.val input s =
        (if 3*7^v ≤ input.length then
          basis.decode v π (P.readKeys prepared a) (nativeRawPacket (reports := 1) (fun j => input.getD j.val false) 0)
          else none).map (fun z => prepared.writeControl g.val [z,xor z (order g)]) := by
    fin_cases g
    all_goals
      have he : a = ⟨0,by decide⟩ := Fin.ext ha
      subst a
      intro stage P prepared basis input
      unfold targetCCZNativeAdvance
      rw [dif_pos stage.isLt]
      change (nativeCCZAuthenticatedControl basis π (P.readKeys prepared ⟨0,by decide⟩) input (order _) |>.map
        (fun z => prepared.writeControl _ [z.1,z.2])) = _
      unfold nativeCCZAuthenticatedControl
      split
      · rw [Option.map_map]
        rfl
      · rfl
  rw [show targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = _ from hRun g a rfl reply]
  rw [if_pos hLen,hRaw]

theorem cczControlledReads (g : Fin 3) : 16 = cczUseReadRoleCount (cczUseControlCut g) := by
  fin_cases g <;> rfl

theorem cczControlledWrites (g : Fin 3) : 5 = cczUseWriteRoleCount (cczUseControlCut g) := by
  fin_cases g <;> rfl

/-- The literal controlled cut applies the two strict native Bell layers,
then writes the four selected output frames and the disjoint virtual Pauli
correction to their original physical slots. -/
theorem targetCCZNativeAdvance_controlled_padded {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (s : NativeCCZKeyState v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (g : Fin 3) :
    let stage := cczUseControlCut g
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let read := P.readKeys s ∘ finCongr (cczControlledReads g)
    let out := finCongr (cczControlledWrites g)
    let write := P.writeKeys s ∘ out
    let c := s.verifierState.privateControl 0 0 g
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let labels := decodeBellPairs v 8 π (fun j => read (bellReadAddressPair j 0))
      (fun j => read (bellReadAddressPair j 1)) ((useBankRawRecord raw).2.1 g)
    targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      P.applyPatch s (labels.map fun z =>
        let i := layerReports tracks (splitLayerLabels split z).1
        let o := layerReports tracks (splitLayerLabels split z).2
        let ready := updateOutputKeys tracks π (fun j : Fin 4 => write j.castSucc)
          (gadgetOutputFrames cnotFrameUpdate c i o)
        let correction := nativeCCZPauliCorrection g c
        fun r => if h : (out.symm r).val < 4 then ready ⟨(out.symm r).val,h⟩
          else absorbLogicalFrame π (write 4) correction.1 correction.2) := by
  intro stage P read out write c reply labels
  have hRaw : (nativeBellRawPair (pairs := 8) (fun j => reply.getD j.val false)) = (useBankRawRecord raw).2.1 g :=
    funext ((targetCCZPaddedDecode_original raw hCount).2.1 g)
  have hLen : 16*(3*7^v) ≤ reply.length := by
    have hn : 16 = (cczUseReadWord stage).length := by fin_cases g <;> rfl
    simpa only [hn,reply,List.length_ofFn] using hCount stage
  have hRun (g : Fin 3) :
      let stage := cczUseControlCut g
      let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
      let read := P.readKeys s ∘ finCongr (cczControlledReads g)
      let out := finCongr (cczControlledWrites g)
      let write := P.writeKeys s ∘ out
      let c := s.verifierState.privateControl 0 0 g
      ∀ input : Str, targetCCZNativeAdvance G fallback split tracks π order stage.val input s =
        P.applyPatch s ((nativeCCZAuthenticatedControlledKeys split tracks g π read write input c).map
          (fun k => k ∘ out.symm)) := by
    fin_cases g <;> intro stage P read out write c input <;>
      change P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks _ π read write input c) = _
    all_goals
      apply congrArg (P.applyPatch s)
      let checked := nativeCCZAuthenticatedControlledKeys split tracks (targetCCZControlOrdinal stage) π read write input c
      change checked = checked.map (fun k => k ∘ out.symm)
      cases checked <;> rfl
  rw [show targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = _ from hRun g reply]
  unfold nativeCCZAuthenticatedControlledKeys
  rw [if_pos hLen,hRaw,Option.map_map]
  rfl

/-- A successful direct check retains both decoded private and masked
public bits at its original chronological member cell. -/
theorem targetCCZWriteControl_read {v : ℕ} (s : NativeCCZKeyState v) (hCount : 3 ≤ s.controls.length)
    (g : Fin 3) (c order : Bool) :
    let next := (s.writeControl g.val [c,xor c order]).verifierState
    next.privateControl 0 0 g = c ∧ next.member 0 0 g = xor c order := by
  intro next
  have hIndex : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
  have hFits : g.val < s.controls.length := g.isLt.trans_le hCount
  unfold NativeCCZVerifierState.privateControl NativeCCZVerifierState.member
  rw [hIndex]
  have hCell : next.controls[g.val]? = some [c,xor c order] := List.getElem?_set_self hFits
  rw [hCell]
  exact ⟨rfl,rfl⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZWorkingKeys


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- Restrict the current physical pads to the data packets still active at
one chronological boundary, in their original working register order. -/
noncomputable def targetCCZNativeWorkingKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) (selected : Fin 3 → Bool) (stage : Fin 11) :
    RegisterKeys v (nativeUseWorkingCount stage) :=
  targetCCZBankKey G fallback s ∘ targetCCZLocalBank ∘ useBankWorkingRole selected stage

/-- The initial native working chart uses the exact six prepared inputs. -/
theorem targetCCZLocalWorkingPlace_initial {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (selected : Fin 3 → Bool) :
    nativeLocalWorkingPlace selected 0 (targetCCZLocalBankPlace G.place) = G.incomingPlace := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change G.place (targetCCZLocalBank (useBankPacketIndex.symm (useBankPacketIndex (useBankWorkingRole selected 0 r))),j) = _
  rw [Equiv.symm_apply_apply]
  fin_cases r <;> rfl

/-- The completed physical working chart uses the actual three survivor
packets in exactly the order in which the target verifier installs them. -/
theorem targetCCZLocalWorkingPlace_survivor {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (selected : Fin 3 → Bool) :
    nativeLocalWorkingPlace selected (Fin.last 10) (targetCCZLocalBankPlace G.place) =
      targetCCZSurvivorPlacement G selected := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change G.place (targetCCZLocalBank (useBankPacketIndex.symm (useBankPacketIndex
    (useBankWorkingRole selected (Fin.last 10) r))),j) = _
  rw [Equiv.symm_apply_apply]
  fin_cases r <;> rfl

theorem targetCCZNativeWorkingKeys_initial {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (keys : RegisterKeys v 6) (selected : Fin 3 → Bool) :
    targetCCZNativeWorkingKeys G fallback (targetCCZInitialKeyState G.incomingPlace keys) selected 0 = keys := by
  funext r
  have he : targetCCZLocalBank (useBankWorkingRole selected 0 r) = .inl r := by fin_cases r <;> rfl
  change targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
    (targetCCZLocalBank (useBankWorkingRole selected 0 r)) = _
  rw [he]
  exact targetCCZBankKey_initial G fallback keys (.inl r)

theorem targetCCZNativeWorkingKeys_survivor {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) :
    let selected := s.verifierState.member 0 0
    targetCCZNativeWorkingKeys G fallback s selected (Fin.last 10) =
      s.live (targetCCZSurvivorPlacement G selected)
        (fun r => targetCCZUseKeyOrigin R fallback selected (targetCCZSurvivorChoice r)) := by
  intro selected
  funext r
  have he : targetCCZLocalBank (useBankWorkingRole selected (Fin.last 10) r) =
      targetCCZSurvivorAddress selected r := by fin_cases r <;> rfl
  change targetCCZBankKey G fallback s (targetCCZLocalBank (useBankWorkingRole selected (Fin.last 10) r)) = _
  rw [he]
  exact (targetCCZBankKey_survivor G fallback s r).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHadamardPauli


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript
open scoped Matrix Kronecker Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate10_TargetBellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate10_TargetBellWord (v : ℕ) := NativeMeasuredWord (cvqcPrivate10_TargetBellWidth v)

/-- The actual ordinary H callback reads the two original clipped packet
words. The Pauli chart flattens precisely that same Bell record. -/
def targetHadamardNativeSelector (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) : cvqcPrivate10_TargetBellWord v :=
  let bits := (List.ofFn raw).take cap
  packBellWords v 1 (fun _ => nativeBellRawPair (pairs := 1) (fun j => bits.getD j.val false) 0)

theorem targetHadamardNativeSelector_accept {reports : ℕ} (v cap : ℕ) (raw : Qubits reports)
    (π : Equiv.Perm (Positions v)) (input first : Pad (Positions v)) (b : BellLabel) :
    targetHadamardNativeSelector v cap raw + (physicalBellWordPad v 1 (fun _ => input) (fun _ => first)).1 ∈
      strictBellWords v 1 π (fun _ => b) ↔
    decodeBell v π input first
      (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0) = some b := by
  unfold targetHadamardNativeSelector
  rw [physicalBellWordPad_accept,decodeBellPairs_eq_some]
  exact ⟨fun h => h 0,fun h _ => h⟩

/-- The actual arbitrary prover step at an ordinary H cut has an exact
Pauli diagonal after the two original consumed pads are reindexed. The
acceptance test is the literal strict H decoder on the original bytes. -/
theorem targetHadamardNativeRaw_twirl {n : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (v cap : ℕ) (s : RoundStep n) (msg : Str) (raw : Qubits s.outW.length)
    (hWidth : 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length)
    (chart : cvqcPrivate10_TargetBellWord v × A ≃ Qubits n)
    (K : Matrix (cvqcPrivate10_TargetBellWord v × A) (cvqcPrivate10_TargetBellWord v × C) ℂ)
    (π : Equiv.Perm (Positions v)) (b : BellLabel) (τ : Matrix (cvqcPrivate10_TargetBellWord v × C) (cvqcPrivate10_TargetBellWord v × C) ℂ) :
    let W := cvqcPrivate10_TargetBellWord v
    let original := (physicalBellPadEquiv v 1).symm
    let report := nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0
    let accept := strictBellWords v 1 π (fun _ => b)
    let M := nativePacketRawRound s (targetHadamardNativeSelector v cap) msg chart raw * K
    let outer := answerOperator s msg raw * K.submatrix chart.symm id
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W,
      if (if 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
          decodeBell v π ((original p).1 0) ((original p).2 0) report else none) = some b then
        let B : Matrix (Qubits n) (W × C) ℂ := outer * nativePacketInputPad p
        B * τ * Bᴴ
      else 0) =
    ∑ q : W × W, ∑ y ∈ accept,
      let R := retainedDecodedPauliBranch (measuredPauliCoeff M) y q
      R * τ * Rᴴ := by
  intro W original report accept M outer
  have hc (p : W × W) :
      targetHadamardNativeSelector v cap raw + p.1 ∈ accept ↔
        decodeBell v π ((original p).1 0) ((original p).2 0) report = some b := by
    have h := targetHadamardNativeSelector_accept v cap raw π ((original p).1 0) ((original p).2 0) b
    have hp : physicalBellWordPad v 1 (fun _ => (original p).1 0) (fun _ => (original p).2 0) = p := by
      have ha : (fun _ : Fin 1 => (original p).1 0) = (original p).1 :=
        funext fun i => congrArg (original p).1 (Subsingleton.elim 0 i)
      have hb : (fun _ : Fin 1 => (original p).2 0) = (original p).2 :=
        funext fun i => congrArg (original p).2 (Subsingleton.elim 0 i)
      rw [ha,hb,← physicalBellPadEquiv_apply,Prod.eta]
      exact (physicalBellPadEquiv v 1).apply_symm_apply p
    rw [hp] at h
    exact h
  simp only [if_pos hWidth,← hc]
  exact nativePacketRawRound_originalPad_twirl s (targetHadamardNativeSelector v cap) msg chart K raw accept τ

/-- The unpadded input at the actual Bell cut, with the authenticated H
resource on the original measured endpoint and surviving endpoint. -/
noncomputable def targetHadamardPauliPlainInput {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (ψ : Qubits n → R → ℂ) :
    cvqcPrivate10_TargetBellWord v × (RegisterBasis v n × R) → ℂ :=
  let zero : Pad (Positions v) := ⟨0,0⟩
  preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ
    fun s : LoadedHadamardBasis v n R =>
      encodeRegister v n (Equiv.refl _) (fun _ => zero) ψ s.2.1 s.2.2 *
        encryptedHadamardResource v (Equiv.refl _) zero zero s.1.1 s.1.2

/-- Every low-weight accepted native H diagonal acts by the ideal logical
Hadamard in its decoded frame, with a scalar depending only on the strict
refinement. The ciphertext operation is arbitrary and acts on the full
surviving reference. -/
theorem targetHadamardNativePauli_lowWeight {R B : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (ψ : Qubits n → R → ℂ)
    (e f : Pad (Positions v)) (b : BellLabel)
    (q : cvqcPrivate10_TargetBellWord v × cvqcPrivate10_TargetBellWord v)
    (hFlip : q.1 = bellPacketFaultWord v 1 (fun _ => e) (fun _ => f))
    (y : cvqcPrivate10_TargetBellWord v) (hY : y ∈ strictBellWords v 1 π (fun _ => b))
    (he : (MeasurementBasis.x.flipSupport e).card < 3^v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3^v)
    (F : (cvqcPrivate10_TargetBellWord v × cvqcPrivate10_TargetBellWord v) → Matrix B (RegisterBasis v n × R) ℂ) :
    let zero : Pad (Positions v) := ⟨0,0⟩
    let raw := (packBellWords v 1).symm (y+q.1) 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let k := Function.update (fun _ => zero) i (absorbLogicalFrame (Equiv.refl _) zero b.1 b.2)
    let φ (p : RegisterBasis v n × R) :=
      encodeRegister v n (Equiv.refl _) k (logicalHadamardAt i ψ) p.1 p.2
    retainedDecodedPauliBranch F y q *ᵥ targetHadamardPauliPlainInput v n π i ψ =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
        (PauliBinary.sign (q.2 ⬝ᵥ (y+q.1)) * authenticatedHadamardCoeff v (Equiv.refl _) zero zero zero rd b) •
          (F q *ᵥ φ)
      else 0 := by
  intro zero raw rd k φ
  rw [nativePacketDecodedPauliBranch_apply]
  let ok := MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f
  let α := authenticatedHadamardCoeff v (Equiv.refl _) zero zero zero rd b
  have hPlain :
      (fun c => targetHadamardPauliPlainInput v n π i ψ (y+q.1,c)) = if ok then α • φ else 0 := by
    funext c
    have hh := loadedHadamard_nativeSlice_lowWeight v n π i ψ y b e f hY he hf c.1 c.2
    by_cases hp : ok
    · rw [if_pos hp]
      change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = α * φ c
      rw [hFlip]
      have hp' : MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f := hp
      simpa only [hFlip,if_pos hp',α,φ,rd,raw,k,zero] using hh
    · rw [if_neg hp,Pi.zero_apply]
      change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = 0
      rw [hFlip]
      have hp' : ¬ (MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) := hp
      simpa only [if_neg hp'] using hh
  rw [hPlain]
  by_cases hp : ok
  · have hp' : MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f := hp
    simp only [if_pos hp,if_pos hp',Matrix.mulVec_smul,smul_smul,α]
  · have hp' : ¬ (MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) := hp
    simp only [if_neg hp,if_neg hp',Matrix.mulVec_zero,smul_zero]

/-- The ordinary H Bell read transports the original data and resource
pads to its measured mask and exact updated live frame. This is the
same virtual frame written by the literal native H callback. -/
theorem targetHadamardNativeOriginalPad_transport {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (first second : Pad (Positions v)) (keys : RegisterKeys v n) (b : BellLabel) (T : Matrix R R ℂ) :
    let P := loadedHadamardPreparation v n i R
    let W : Matrix (cvqcPrivate10_TargetBellWord v × (RegisterBasis v n × R)) (LoadedHadamardBasis v n R) ℂ :=
      preparePhysicalBellRead v 1 (Equiv.refl _) P
    let U : Matrix (cvqcPrivate10_TargetBellWord v × (RegisterBasis v n × R)) (LoadedHadamardBasis v n R) ℂ :=
      preparePhysicalBellRead v 1 π P
    let liveKey := Function.update keys i (absorbLogicalFrame π second b.1 b.2)
    let frame := Function.update (fun _ : Fin n => (false,false)) i b
    let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
    let P₀ := packetPairPadMatrix v π first second ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ T)
    let P₁ := packetBankPadMatrix π liveKey ⊗ₖ T
    let head := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => first)
    let U' : Matrix (cvqcPrivate10_TargetBellWord v × (RegisterBasis v n × R)) (LoadedHadamardBasis v n R) ℂ :=
      ((1 : Matrix (cvqcPrivate10_TargetBellWord v) (cvqcPrivate10_TargetBellWord v) ℂ) ⊗ₖ Fᴴ) * U
    ∃ phase : ZMod 2, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix head ⊗ₖ P₁) * U') := by
  intro P W U liveKey frame F P₀ P₁ head U'
  let rawKey := Function.update keys i second
  let Praw := packetBankPadMatrix π rawKey ⊗ₖ T
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) first).1; k.x ⬝ᵥ k.z
  let correction := ∑ j, (rawKey j).z ⬝ᵥ logicalPhysicalMask π (frame j).1
  have hNative : W * P₀ = PauliBinary.sign phase • ((wordPadMatrix head ⊗ₖ Praw) * U) :=
    nativeLoadedHadamard_clearPadMatrix_transport v n π i first second keys T
  have hKeys : (fun j => absorbLogicalFrame π (rawKey j) (frame j).1 (frame j).2) = liveKey := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [rawKey,liveKey,frame,Function.update_self]
    · simp only [rawKey,liveKey,frame,Function.update_of_ne h]
      have hz : logicalPhysicalMask π false = 0 := by
        funext a
        simp [logicalPhysicalMask,dataMask]
      simp only [absorbLogicalFrame,hz,add_zero]
  have hAbsorb := packetBankPadMatrix_absorbLogicalFrame π rawKey frame
  rw [hKeys] at hAbsorb
  have hF : Praw = PauliBinary.sign correction • (P₁ * Fᴴ) := by
    unfold Praw
    rw [hAbsorb,Matrix.smul_kronecker]
    congr 1
    unfold P₁ F
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  exact ⟨phase+correction,nativePadTransport_absorbOutput W U P₀ Praw P₁ F head phase correction hNative hF⟩

/-- A high-weight ordinary H label hitting a checked trap vanishes on the
accepted raw diagonal, for any outer ciphertext continuation. -/
theorem targetHadamardNativePauli_trapZero {R B : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (ψ : Qubits n → R → ℂ)
    (e f : Pad (Positions v)) (b : BellLabel)
    (q : cvqcPrivate10_TargetBellWord v × cvqcPrivate10_TargetBellWord v)
    (hFlip : q.1 = bellPacketFaultWord v 1 (fun _ => e) (fun _ => f))
    (y : cvqcPrivate10_TargetBellWord v) (hY : y ∈ strictBellWords v 1 π (fun _ => b))
    (hTrap : ¬ ((MeasurementBasis.x.flipSupport e).map π.symm.toEmbedding ⊆ MeasurementBasis.x.unchecked ∧
      (MeasurementBasis.z.flipSupport f).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked))
    (F : (cvqcPrivate10_TargetBellWord v × cvqcPrivate10_TargetBellWord v) → Matrix B (RegisterBasis v n × R) ℂ) :
    retainedDecodedPauliBranch F y q *ᵥ targetHadamardPauliPlainInput v n π i ψ = 0 := by
  rw [nativePacketDecodedPauliBranch_apply]
  have hZero : (fun c => targetHadamardPauliPlainInput v n π i ψ (y+q.1,c)) = 0 := by
    funext c
    change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = 0
    rw [hFlip]
    exact hadamardLoaded_trap_zero v n π i ψ y b e f hY hTrap c
  rw [hZero,Matrix.mulVec_zero,smul_zero]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZAdaptiveKeys


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity TrapCode TriorthogonalCCZ HonestSourceEval

/-- Every field of a typed target cut depends only on member bits already
available at that cut, including the accepted roster origins of its pads. -/
theorem targetCCZPlacedUse_agrees {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (early late : Fin 3 → Bool) (cut : Fin 10)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ cut.val → early g = late g) :
    targetCCZPlacedUse G fallback split tracks early cut = targetCCZPlacedUse G fallback split tracks late cut := by
  have hRead (r : Fin (cczUseReadRoleCount cut)) := cczUseReadRole_agrees split tracks
    (fun _ => early) (fun _ => late) 0 cut hKnown r
  have hWrite (r : Fin (cczUseUpdateChoices tracks 0 cut).length) := cczUseUpdateRole_agrees tracks
    (fun _ => early) (fun _ => late) 0 cut hKnown r
  unfold targetCCZPlacedUse
  congr 1
  · exact targetCCZReadPlacement_agrees G.place split tracks early late cut hKnown
  · have he : targetCCZWriteAddress tracks early cut = targetCCZWriteAddress tracks late cut := by
      apply Function.Embedding.ext
      intro r
      exact congrArg (Sum.map id TargetCCZAuxPacket.fromUseAddress) (hWrite r)
    unfold targetCCZWritePlacement
    rw [he]
  · funext r
    rw [targetCCZOrigin_resolved,targetCCZOrigin_resolved,hRead r]
  · funext r
    rw [targetCCZOrigin_resolved,targetCCZOrigin_resolved,hWrite]

/-- After a passing direct cut, the literal grouped reply has installed
both its private control and the masked public member at the right cell. -/
theorem targetCCZDirectControl_onPadded {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (s next : NativeCCZKeyState v) (hControls : 3 ≤ s.controls.length)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports) (g : Fin 3) :
    let stage : Fin 10 := ![1,5,7] g
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next →
      ∃ decoded : Bool,
        next.controls[g.val]? = some [decoded,xor decoded (order g)] ∧
        next.verifierState.privateControl 0 0 g = decoded ∧
        next.verifierState.member 0 0 g = xor decoded (order g) := by
  intro stage reply h
  let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
  let prepared := if g = 0 then P.applyOpening stage s else s
  rw [targetCCZNativeAdvance_direct_padded G fallback split tracks π order s raw hCount g] at h
  obtain ⟨d,_,hNext⟩ := Option.map_eq_some_iff.mp h
  change prepared.writeControl g.val [d,xor d (order g)] = next at hNext
  have hPrepared : prepared.controls = s.controls := by
    unfold prepared
    split <;> rfl
  have hFits : g.val < prepared.controls.length := by rw [hPrepared]; exact g.isLt.trans_le hControls
  subst next
  exact ⟨d,List.getElem?_set_self hFits,targetCCZWriteControl_read prepared (by rwa [hPrepared]) g d (order g)⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZKeyTrajectory


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection TriorthogonalCCZ

private theorem cvqcPrivate12_useHKeys_usePauliKeys_comm {v : ℕ} (π : Equiv.Perm (Positions v)) (i j : Fin 6)
    (h : i ≠ j) (g : Fin 4) (b : BellLabel) (x z : Bool) (p : NativeUseKeys v) :
    useHKeys π i g b (usePauliKeys π j x z p) = usePauliKeys π j x z (useHKeys π i g b p) := by
  funext k
  have hWire : useWire i ≠ useWire j := fun he => h (Sum.inl.inj he)
  have hFresh : useHadamardEndpoint g ≠ useWire j := by decide +revert
  by_cases hi : k = useWire i
  · rw [hi,useHKeys_live,usePauliKeys_away π j x z p _ hFresh,
      usePauliKeys_away π j x z _ _ hWire,useHKeys_live]
  by_cases hg : k = useHadamardEndpoint g
  · rw [hg,useHKeys_consumed,usePauliKeys_away π j x z p _ hWire,
      usePauliKeys_away π j x z _ _ hFresh,useHKeys_consumed]
  rw [useHKeys_away π i g b _ k hi hg]
  by_cases hj : k = useWire j
  · rw [hj,usePauliKeys_at,usePauliKeys_at,useHKeys_away π i g b _ _ (Ne.symm hWire) (Ne.symm hFresh)]
  · rw [usePauliKeys_away π j x z _ k hj,usePauliKeys_away π j x z _ k hj,useHKeys_away π i g b _ k hi hg]

/-- The literal target verifier folds its first virtual Z correction into
the preceding controlled cut. This shifts only the one intermediate
boundary before the disjoint H on the next working wire. -/
def targetCCZAlignedBoundaryKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v)
    (s : Fin 11) : NativeUseKeys v :=
  let keys := nativeUseBoundaryKeys split tracks π decoded initial s
  if s = 4 then usePauliKeys π 2 false (useDecodedBit decoded.2.2 0) keys else keys

/-- The analytic key map of the literal target callback at one physical cut.
The earlier application of the disjoint Pauli correction affects only the
first controlled cut and the immediately following Hadamard cut. -/
noncomputable def targetCCZAlignedAfterKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord)
    (s : Fin 10) (initial : NativeUseKeys v) : NativeUseKeys v :=
  let next := nativeUseAfterReportKeys split tracks π decoded (nativeUseLayerGroup s) initial
  if s = 3 then usePauliKeys π 2 false (useDecodedBit decoded.2.2 0) next
  else if s = 4 then useHKeys π 1 2 (decoded.1 2) initial
  else next

theorem targetCCZAlignedBoundaryKeys_succ {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v)
    (s : Fin 10) :
    targetCCZAlignedBoundaryKeys split tracks π decoded initial s.succ =
      targetCCZAlignedAfterKeys split tracks π decoded s
        (nativeUsePreludeKeys s (targetCCZAlignedBoundaryKeys split tracks π decoded initial s.castSucc)) := by
  fin_cases s <;> try rfl
  let pre := nativeUseBoundaryKeys split tracks π decoded initial (4 : Fin 11)
  change usePauliKeys π 2 false (useDecodedBit decoded.2.2 0) (useHKeys π 1 2 (decoded.1 2) pre) =
    useHKeys π 1 2 (decoded.1 2) (usePauliKeys π 2 false (useDecodedBit decoded.2.2 0) pre)
  exact (cvqcPrivate12_useHKeys_usePauliKeys_comm π 1 2 (by decide) 2 (decoded.1 2) false (useDecodedBit decoded.2.2 0) pre).symm

theorem targetCCZAlignedBoundaryKeys_initial {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v) :
    targetCCZAlignedBoundaryKeys split tracks π decoded initial 0 = initial := rfl

theorem targetCCZAlignedBoundaryKeys_final {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v) :
    targetCCZAlignedBoundaryKeys split tracks π decoded initial (Fin.last 10) =
      useKeyTrajectory split tracks π decoded.1 decoded.2.1 decoded.2.2 initial := rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalPadTape


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev cvqcPrivate13_TargetPad (v : ℕ) := Report v × Report v

private noncomputable def cvqcPrivate13_targetPadFocus {n k : ℕ} (select : Fin k ↪ Fin n) (D F : Type*) :
    ((Fin n → D) × F) ≃ (((Fin k → D) × F) × (OutsideSelection select → D)) where
  toFun p := (((selectedRegister select D p.1).1,p.2),(selectedRegister select D p.1).2)
  invFun p := ((selectedRegister select D).symm (p.1.1,p.2),p.1.2)
  left_inv p := by simp only [Prod.eta,Equiv.symm_apply_apply]
  right_inv p := by simp only [Equiv.apply_symm_apply,Prod.eta]

/-- Lift a local pad equivalence to the whole original live register.
All outside packet pads keep their original indices. -/
private noncomputable def cvqcPrivate13_targetLiftPadEquiv {n k : ℕ} {D F R : Type*} (select : Fin k ↪ Fin n)
    (eLocal : ((Fin k → D) × F) ≃ ((Fin k → D) × R)) : ((Fin n → D) × F) ≃ ((Fin n → D) × R) :=
  (cvqcPrivate13_targetPadFocus select D F).trans
    ((eLocal.prodCongr (Equiv.refl _)).trans (cvqcPrivate13_targetPadFocus select D R).symm)

private def cvqcPrivate13_targetHadamardPadAddress {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩

private abbrev cvqcPrivate13_TargetHadamardMeasuredPad (v : ℕ) :=
  NativeFixedTranscript.NativeMeasuredWord (1*(3*7^v+3*7^v)) ×
    NativeFixedTranscript.NativeMeasuredWord (1*(3*7^v+3*7^v))

private noncomputable def cvqcPrivate13_targetHadamardLocalPadEquiv (v : ℕ) (π : Equiv.Perm (Positions v)) (b : BellLabel) :
    ((Fin 1 → cvqcPrivate13_TargetPad v) × (cvqcPrivate13_TargetPad v × cvqcPrivate13_TargetPad v)) ≃
      ((Fin 1 → cvqcPrivate13_TargetPad v) × cvqcPrivate13_TargetHadamardMeasuredPad v) :=
  let pad := padComponents (Positions v)
  let pack := Equiv.arrowCongr (Equiv.refl (Fin 1)) pad
  let first := (Equiv.funUnique (Fin 1) (cvqcPrivate13_TargetPad v)).symm.trans pack
  let bell := (pack.prodCongr first).trans (physicalBellPadEquiv v 1)
  let kept := (pad.trans ((absorbLogicalFrameEquiv π b.1 b.2).trans pad.symm)).trans
    (Equiv.funUnique (Fin 1) (cvqcPrivate13_TargetPad v)).symm
  (Equiv.prodAssoc _ _ _).symm.trans ((bell.prodCongr kept).trans (Equiv.prodComm _ _))

/-- Exact original ordinary H pads, retaining the fresh second endpoint
with its actual decoded frame, and moving both consumed masks to the
Bell measurement word. -/
noncomputable def targetHadamardOriginalPadEquiv {n : ℕ} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) :
    ((Fin n → cvqcPrivate13_TargetPad v) × (cvqcPrivate13_TargetPad v × cvqcPrivate13_TargetPad v)) ≃
      ((Fin n → cvqcPrivate13_TargetPad v) × cvqcPrivate13_TargetHadamardMeasuredPad v) :=
  cvqcPrivate13_targetLiftPadEquiv (cvqcPrivate13_targetHadamardPadAddress i) (cvqcPrivate13_targetHadamardLocalPadEquiv v π b)

theorem targetHadamardOriginalPadEquiv_measured {n : ℕ} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel)
    (old : Fin n → cvqcPrivate13_TargetPad v) (first second : cvqcPrivate13_TargetPad v) :
    (targetHadamardOriginalPadEquiv v π i b (old,first,second)).2 =
      physicalBellWordPad v 1 (fun _ => padComponents _ (old i)) (fun _ => padComponents _ first) :=
  physicalBellPadEquiv_apply v 1 _ _

theorem targetHadamardOriginalPadEquiv_live {n : ℕ} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel)
    (old : Fin n → cvqcPrivate13_TargetPad v) (first second : cvqcPrivate13_TargetPad v) :
    (padComponents (Positions v) ∘ (targetHadamardOriginalPadEquiv v π i b (old,first,second)).1) =
      Function.update (padComponents (Positions v) ∘ old) i
        (absorbLogicalFrame π (padComponents _ second) b.1 b.2) := by
  funext j
  let e := cvqcPrivate13_targetHadamardPadAddress i
  let next := (cvqcPrivate13_targetHadamardLocalPadEquiv v π b (old ∘ e,first,second)).1
  change padComponents _ ((selectedRegister e (cvqcPrivate13_TargetPad v)).symm (next,fun s => old s.val) j) = _
  by_cases hj : j = i
  · subst j
    have hAt : e 0 = i := rfl
    conv_lhs => rw [← hAt,selectedRegister_symm_used]
    rw [Function.update_self]
    exact (padComponents (Positions v)).apply_symm_apply _
  · have ho : j ∉ Set.range e := fun ⟨k,hk⟩ => hj hk.symm
    have h := selectedRegister_symm_unused e next (fun s : OutsideSelection e => old s.val) ⟨j,ho⟩
    rw [h,Function.update_of_ne hj]
    rfl

def targetCCZIncomingPadSlots : Fin 3 ↪ UsePadSlot where
  toFun i := useWire (Fin.natAdd 3 i)
  inj' a b h := by
    apply Fin.ext
    have hh := congrArg Fin.val (Sum.inl.inj h)
    change 3+a.val = 3+b.val at hh
    omega

/-- All fresh CCZ pads, in the original invocation's magic and auxiliary
slots. The three incoming data pad slots are supplied by the preceding
live register. -/
abbrev targetCCZFreshPads (v : ℕ) :=
  ({j : UsePadSlot // j ∉ Set.range targetCCZIncomingPadSlots} → cvqcPrivate13_TargetPad v) × UseAuxiliaryPads (cvqcPrivate13_TargetPad v)

private noncomputable def cvqcPrivate13_targetCCZInputPadSplit (v : ℕ) :
    (UsePadSlot → cvqcPrivate13_TargetPad v) ≃ (Fin 3 → cvqcPrivate13_TargetPad v) ×
      ({j : UsePadSlot // j ∉ Set.range targetCCZIncomingPadSlots} → cvqcPrivate13_TargetPad v) :=
  let e := targetCCZIncomingPadSlots
  let index := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  (Equiv.arrowCongr index.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

noncomputable def targetCCZLocalInputPadEquiv (v : ℕ) :
    ((Fin 3 → cvqcPrivate13_TargetPad v) × targetCCZFreshPads v) ≃ OriginalUsePads v :=
  (Equiv.prodAssoc _ _ _).symm.trans ((cvqcPrivate13_targetCCZInputPadSplit v).symm.prodCongr (Equiv.refl _))

/-- The actual original CCZ pad equivalence on the chosen target operands.
All live data pads, measured masks, and retired lower-track masks are
recovered from precisely the original full live and fresh key tape. -/
noncomputable def targetCCZOriginalPadEquiv {n : ℕ} (v : ℕ) (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    ((Fin n → cvqcPrivate13_TargetPad v) × targetCCZFreshPads v) ≃
      ((Fin n → cvqcPrivate13_TargetPad v) × UseConsumedPads (cvqcPrivate13_TargetPad v) × UseDiscardedPads (cvqcPrivate13_TargetPad v)) :=
  cvqcPrivate13_targetLiftPadEquiv select
    ((targetCCZLocalInputPadEquiv v).trans (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2))

/-- The original CCZ input pad data recover exactly the prepared resource
table and current input data pads when placed in the same selected slots. -/
theorem targetCCZLocalInputPadEquiv_of_original (v : ℕ) (data : Fin 3 → cvqcPrivate13_TargetPad v) (p : OriginalUsePads v)
    (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = data i) :
    targetCCZLocalInputPadEquiv v (data,(fun j => p.1 j.val),p.2) = p := by
  have hOne : (cvqcPrivate13_targetCCZInputPadSplit v p.1).1 = data := funext hData
  have hTwo : (cvqcPrivate13_targetCCZInputPadSplit v p.1).2 = fun j => p.1 j.val := rfl
  have h := (cvqcPrivate13_targetCCZInputPadSplit v).symm_apply_apply p.1
  change (cvqcPrivate13_targetCCZInputPadSplit v).symm ((cvqcPrivate13_targetCCZInputPadSplit v p.1).1,(cvqcPrivate13_targetCCZInputPadSplit v p.1).2) = p.1 at h
  rw [hOne,hTwo] at h
  exact Prod.ext h rfl

/-- Where the original accepted roster supplies the fresh keys, the same
complete key table produces the consumed and discarded pads. -/
theorem targetCCZOriginalPadEquiv_spent {n : ℕ} (v : ℕ) (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (keys : Fin n → cvqcPrivate13_TargetPad v)
    (p : OriginalUsePads v) (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = keys (select i)) :
    (targetCCZOriginalPadEquiv v select split tracks π b (keys,(fun j => p.1 j.val),p.2)).2 =
      (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2 p).2 := by
  change (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2
    (targetCCZLocalInputPadEquiv v (keys ∘ select,(fun j => p.1 j.val),p.2))).2 = _
  rw [targetCCZLocalInputPadEquiv_of_original v (keys ∘ select) p hData]

/-- The outgoing full logical pad table agrees with the literal
three-packet key trajectory, keeping all other original live keys. -/
theorem targetCCZOriginalPadEquiv_live {n : ℕ} (v : ℕ) (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (keys : Fin n → cvqcPrivate13_TargetPad v)
    (p : OriginalUsePads v) (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = keys (select i)) :
    (padComponents (Positions v) ∘ (targetCCZOriginalPadEquiv v select split tracks π b
      (keys,(fun j => p.1 j.val),p.2)).1) =
      LivePreparedRoster.replaceKeys select (padComponents (Positions v) ∘ keys)
        (fun j => useKeyTrajectory split tracks π b.1 b.2.1 b.2.2 (originalNativeUseKeys p) (useWire (j.castAdd 3))) := by
  let after := ((originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2) p).1
  have h := targetCCZLocalInputPadEquiv_of_original v (keys ∘ select) p hData
  have hLocal :
      ((targetCCZLocalInputPadEquiv v).trans (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2))
        (keys ∘ select,(fun j => p.1 j.val),p.2) = (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2) p := by
    rw [Equiv.trans_apply,h]
  funext j
  change padComponents _ ((selectedRegister select (cvqcPrivate13_TargetPad v)).symm
    ((((targetCCZLocalInputPadEquiv v).trans (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2))
        (keys ∘ select,(fun j => p.1 j.val),p.2)).1,fun s => keys s.val) j) = _
  rw [hLocal]
  by_cases hj : j ∈ Set.range select
  · obtain ⟨i,rfl⟩ := hj
    rw [selectedRegister_symm_used,LivePreparedRoster.replaceKeys_written]
    exact useKeyTables_live split tracks π b.1 b.2.1 b.2.2 p.1 i
  · rw [show (selectedRegister select (cvqcPrivate13_TargetPad v)).symm (after,fun s => keys s.val) j = keys j from
        selectedRegister_symm_unused select after (fun s => keys s.val) ⟨j,hj⟩]
    have h' : ¬∃ i, select i = j := hj
    rw [LivePreparedRoster.replaceKeys,dif_neg h']
    rfl

/-- One original cut on an arbitrary live register. The fresh keys and
the measured or retired keys can vary in size at each cut. -/
structure TargetGatePadCut (Keys : Type) where
  Fresh : Type
  Spent : Type
  freshFintype : Fintype Fresh
  spentFintype : Fintype Spent
  reindex : (Keys × Fresh) ≃ (Keys × Spent)

/-- The ordinary native H cut, with both directional pad changes recovered
from its fixed original decoded report. -/
noncomputable def targetHadamardPadCut {v n : ℕ} (π : Equiv.Perm (Positions v)) (i : Fin n)
    (b : BellLabel) : TargetGatePadCut (Fin n → cvqcPrivate13_TargetPad v) where
  Fresh := cvqcPrivate13_TargetPad v × cvqcPrivate13_TargetPad v
  Spent := cvqcPrivate13_TargetHadamardMeasuredPad v
  freshFintype := inferInstance
  spentFintype := inferInstance
  reindex := targetHadamardOriginalPadEquiv v π i b

private abbrev cvqcPrivate13_TargetCCZMeasuredPad (v : ℕ) (g : NativeUseGroup) :=
  NativeFixedTranscript.NativeMeasuredWord (g.width v) × NativeFixedTranscript.NativeMeasuredWord (g.width v)

/-- The CCZ measured pads are written in the ten actual cut coordinates,
including the Bell CNOT and X-basis orientation. -/
noncomputable def targetCCZMeasuredPadTableEquiv (v : ℕ) : UseConsumedPads (cvqcPrivate13_TargetPad v) ≃
    (∀ s : Fin 10, cvqcPrivate13_TargetCCZMeasuredPad v (nativeUseLayerGroup s)) :=
  let atCut (s : Fin 10) : nativeUseGroupEquiv s = nativeUseLayerGroup s :=
    congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt).symm)
  (useConsumedMeasurementBasis v).trans ((packNativeUseGroupPads v).trans
    ((Equiv.piCongrLeft' (cvqcPrivate13_TargetCCZMeasuredPad v) nativeUseGroupEquiv.symm).trans
      (Equiv.piCongrRight fun s => Equiv.cast (congrArg (cvqcPrivate13_TargetCCZMeasuredPad v) (atCut s)))))

private theorem cvqcPrivate13_targetCCZMeasuredPadTableEquiv_apply (v : ℕ) (p : UseConsumedPads (cvqcPrivate13_TargetPad v))
    (s : Fin 10) : targetCCZMeasuredPadTableEquiv v p s =
      packNativeUseGroupPads v (useConsumedMeasurementBasis v p) (nativeUseLayerGroup s) := by
  let atCut : nativeUseGroupEquiv s = nativeUseLayerGroup s :=
    congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt).symm)
  let f := packNativeUseGroupPads v (useConsumedMeasurementBasis v p)
  change cast (congrArg (cvqcPrivate13_TargetCCZMeasuredPad v) atCut) (f (nativeUseGroupEquiv s)) = _
  have h {g g' : NativeUseGroup} (e : g = g') : cast (congrArg (cvqcPrivate13_TargetCCZMeasuredPad v) e) (f g) = f g' := by
    cases e
    rfl
  exact h atCut

/-- The full ten-cut native CCZ invocation in its actual logical operand
order, retaining the retired lower-track keys. -/
noncomputable def targetCCZPadCut {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) : TargetGatePadCut (Fin n → cvqcPrivate13_TargetPad v) where
  Fresh := targetCCZFreshPads v
  Spent := (∀ s : Fin 10, cvqcPrivate13_TargetCCZMeasuredPad v (nativeUseLayerGroup s)) × UseDiscardedPads (cvqcPrivate13_TargetPad v)
  freshFintype := by
    let A := {j : UsePadSlot // j ∉ Set.range targetCCZIncomingPadSlots}
    let a : Fintype A := Fintype.ofInjective (fun j : A => j.val) Subtype.val_injective
    let f : Fintype (A → cvqcPrivate13_TargetPad v) := @Pi.instFintype A _ (Classical.decEq _) a (fun _ => inferInstance)
    exact @instFintypeProd _ _ f (inferInstanceAs (Fintype (UseAuxiliaryPads (cvqcPrivate13_TargetPad v))))
  spentFintype := inferInstance
  reindex := (targetCCZOriginalPadEquiv v select split tracks π b).trans
    ((Equiv.refl _).prodCongr ((targetCCZMeasuredPadTableEquiv v).prodCongr (Equiv.refl _)))

/-- The pad consumed at the original CCZ cut equals the corresponding
projection of the global tape, with all earlier keys propagated. -/
theorem targetCCZPadCut_measured {n v : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (keys : Fin n → cvqcPrivate13_TargetPad v)
    (p : OriginalUsePads v) (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = keys (select i))
    (s : Fin 10) :
    let g := nativeUseLayerGroup s
    ((targetCCZPadCut select split tracks π b).reindex (keys,(fun j => p.1 j.val),p.2)).2.1 s =
      g.physicalWordPad v (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p)
        (originalNativeUseAux p) g) := by
  dsimp only
  let g := nativeUseLayerGroup s
  change targetCCZMeasuredPadTableEquiv v
    (targetCCZOriginalPadEquiv v select split tracks π b (keys,(fun j => p.1 j.val),p.2)).2.1 s = _
  rw [targetCCZOriginalPadEquiv_spent v select split tracks π b keys p hData]
  have h := nativeUseGroupMeasuredPads_eq_original split tracks π b p g
  dsimp only at h
  rw [← h,nativeUseGroup_physicalWordPad_eq_packed]
  exact cvqcPrivate13_targetCCZMeasuredPadTableEquiv_apply v _ s

/-- The original fresh key tape whose width is determined by each
successive H or CCZ instruction. -/
abbrev targetFreshPadSuffix {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) : ℕ → ℕ → Type
  | _, 0 => Unit
  | k, h+1 => (cut k).Fresh × targetFreshPadSuffix cut (k+1) h

/-- The consumed and retired key tape in the same chronological order. -/
abbrev targetSpentPadSuffix {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) : ℕ → ℕ → Type
  | _, 0 => Unit
  | k, h+1 => (cut k).Spent × targetSpentPadSuffix cut (k+1) h

noncomputable instance targetFreshPadSuffixFintype {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) :
    ∀ k h, Fintype (targetFreshPadSuffix cut k h)
  | _, 0 => inferInstanceAs (Fintype Unit)
  | k, h+1 => @instFintypeProd _ _ (cut k).freshFintype (targetFreshPadSuffixFintype cut (k+1) h)

noncomputable instance targetSpentPadSuffixFintype {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) :
    ∀ k h, Fintype (targetSpentPadSuffix cut k h)
  | _, 0 => inferInstanceAs (Fintype Unit)
  | k, h+1 => @instFintypeProd _ _ (cut k).spentFintype (targetSpentPadSuffixFintype cut (k+1) h)

/-- Reindex the original uniform key tape in actual chronological order.
The current live output is passed to the next cut and the measured and
retired variables retain the positions of their original cuts. -/
noncomputable def targetOriginalPadTapeEquiv {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) :
    ∀ k h, (Keys × targetFreshPadSuffix cut k h) ≃ (Keys × targetSpentPadSuffix cut k h)
  | _, 0 => Equiv.refl _
  | k, h+1 =>
    let head := (cut k).reindex
    let tail := targetOriginalPadTapeEquiv cut (k+1) h
    { toFun := fun x =>
        let a := head (x.1,x.2.1)
        let b := tail (a.1,x.2.2)
        (b.1,a.2,b.2)
      invFun := fun x =>
        let b := tail.symm (x.1,x.2.2)
        let a := head.symm (b.1,x.2.1)
        (a.1,a.2,b.2)
      left_inv := by
        rintro ⟨keys,fresh,rest⟩
        dsimp only
        simp only [Prod.eta,Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨keys,spent,rest⟩
        dsimp only
        simp only [Prod.eta,Equiv.apply_symm_apply] }

theorem targetOriginalPadTapeEquiv_step {Keys : Type} (cut : ℕ → TargetGatePadCut Keys)
    (k h : ℕ) (keys : Keys) (fresh : (cut k).Fresh) (rest : targetFreshPadSuffix cut (k+1) h) :
    targetOriginalPadTapeEquiv cut k (h+1) (keys,fresh,rest) =
      let localPads := (cut k).reindex (keys,fresh)
      let future := targetOriginalPadTapeEquiv cut (k+1) h (localPads.1,rest)
      (future.1,localPads.2,future.2) := rfl

/-- Every observable on the final live and chronological spent pads
has exactly its independent product average. The observable may retain
the fixed literal raw transcript and arbitrary coherent reference. -/
theorem average_targetOriginalPadTape {Keys : Type} [Fintype Keys] (cut : ℕ → TargetGatePadCut Keys)
    (k h : ℕ) (f : Keys → targetSpentPadSuffix cut k h → ℂ) :
    (Fintype.card (Keys × targetFreshPadSuffix cut k h) : ℂ)⁻¹ *
      (∑ tape : Keys × targetFreshPadSuffix cut k h,
        let out := targetOriginalPadTapeEquiv cut k h tape
        f out.1 out.2) =
    (Fintype.card (Keys × targetSpentPadSuffix cut k h) : ℂ)⁻¹ *
      ∑ keys, ∑ spent, f keys spent := by
  let e := targetOriginalPadTapeEquiv cut k h
  rw [Fintype.card_congr e,Equiv.sum_comp e (fun p => f p.1 p.2),Fintype.sum_prod_type]

/-- At a fixed literal transcript, a refinement can choose its own exact
key equivalence. Only the unique original strict decode contributes,
and rejecting original tapes contribute zero. -/
theorem average_targetOriginalPadTape_decode {Original Decoded : Type} {Reindexed : Decoded → Type}
    [Fintype Original] [Fintype Decoded] [∀ b, Fintype (Reindexed b)]
    (decode : Original → Option Decoded) (reindex : ∀ b, Original ≃ Reindexed b)
    (observable : ∀ b, Reindexed b → ℂ) :
    (Fintype.card Original : ℂ)⁻¹ * (∑ tape, match decode tape with
      | none => 0
      | some b => observable b (reindex b tape)) =
      ∑ b, (Fintype.card (Reindexed b) : ℂ)⁻¹ * ∑ tape : Reindexed b,
        if decode ((reindex b).symm tape) = some b then observable b tape else 0 := by
  have hAt (tape : Original) :
      (match decode tape with
      | none => 0
      | some b => observable b (reindex b tape)) =
        ∑ b, if decode tape = some b then observable b (reindex b tape) else 0 := by
    cases h : decode tape with
    | none => simp
    | some a => simp only [Option.some.injEq,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [hAt]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.card_congr (reindex b)]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    (reindex b).sum_comp (fun p => if decode ((reindex b).symm p) = some b then observable b p else 0)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHadamardKeys


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

/-- The four literal H checks consume the designated current working
packet alongside the first endpoint of its original prepared H pair. -/
def targetCCZHadamardSite (g : Fin 4) : Fin (nativeUseWorkingCount (cczUseOpenHadamard g).castSucc) :=
  ⟨(![5,1,1,2] : Fin 4 → ℕ) g,by fin_cases g <;> decide⟩

theorem targetCCZHadamardRead_working (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (g : Fin 4) :
    let stage := cczUseOpenHadamard g
    targetCCZReadAddress split tracks selected stage ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩ =
      targetCCZLocalBank (useBankWorkingRole selected stage.castSucc (targetCCZHadamardSite g)) := by
  intro stage
  let site := targetCCZHadamardSite g
  let i := site.castLE (show nativeUseWorkingCount stage.castSucc ≤ 6 from by fin_cases g <;> decide)
  have hRole : cczUseReadRole split tracks 0 stage ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩ =
      useActiveAddress 0 stage i := by fin_cases g <;> rfl
  change Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks 0 stage _)) =
      targetCCZLocalBank (useBankWorkingRole selected stage.castSucc site)
  rw [hRole,useWorkingRole_eq_active,targetCCZLocalBank_apply]
  congr 1

theorem targetCCZHadamardRead_first (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (g : Fin 4) :
    targetCCZReadAddress split tracks selected (cczUseOpenHadamard g) ⟨1,cczHadamardReads g⟩ =
      .inr (.hadamard g 0) := by
  let stage := cczUseOpenHadamard g
  have hRole : cczUseReadRole split tracks 0 stage ⟨1,cczHadamardReads g⟩ = useHadamard 0 g 0 := by
    fin_cases g <;> rfl
  change Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks 0 stage _)) = _
  rw [hRole]
  change Sum.inr (TargetCCZAuxPacket.fromUseAddress
    (if selected 0 then CCZNodeAuxPacket.useH 0 g 0 else CCZNodeAuxPacket.useH 0 g 0)) = _
  rw [ite_self]
  exact congrArg Sum.inr (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g 0))

theorem targetCCZHadamardWrite_recipient (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (g : Fin 4) :
    targetCCZWriteAddress tracks selected (cczUseOpenHadamard g) ⟨0,by fin_cases g <;> exact Nat.zero_lt_succ 0⟩ =
      .inr (.hadamard g 1) := by
  let stage := cczUseOpenHadamard g
  have hRole (r : Fin (cczUseUpdateChoices tracks 0 stage).length) :
      (cczUseUpdateChoices tracks 0 stage)[r] = useHadamard 0 g 1 := by
    fin_cases g <;> change Fin 1 at r <;> fin_cases r <;> rfl
  let r : Fin (cczUseUpdateChoices tracks 0 stage).length := ⟨0,by fin_cases g <;> exact Nat.zero_lt_succ 0⟩
  change Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => selected) (cczUseUpdateChoices tracks 0 stage)[r]) = _
  rw [hRole r]
  change Sum.inr (TargetCCZAuxPacket.fromUseAddress
    (if selected 0 then CCZNodeAuxPacket.useH 0 g 1 else CCZNodeAuxPacket.useH 0 g 1)) = _
  rw [ite_self]
  exact congrArg Sum.inr (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g 1))

/-- The working pad of an H operand agrees with the ideal grouped decoder.
The earlier disjoint Z mask never touches the intervening H operand. -/
theorem targetCCZHadamardPreKey_eq {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v) (g : Fin 4) :
    let i := useWire (![5,1,1,2] g)
    targetCCZAlignedBoundaryKeys split tracks π decoded initial (cczUseOpenHadamard g).castSucc i =
      nativeUsePreGroupKeys split tracks π decoded initial (.hadamard g) i := by
  fin_cases g
  · change initial (useWire 5) = useCNOTKeys 1 4 (by decide)
      (useCNOTKeys 0 3 (by decide) initial) (useWire 5)
    rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
  · rfl
  · intro i
    change usePauliKeys π 2 false (useDecodedBit decoded.2.2 0)
      (nativeUseBoundaryKeys split tracks π decoded initial 4) i = _
    rw [usePauliKeys_away _ _ _ _ _ _ (by decide)]
    rfl
  · rfl

/-- The initial grouped CNOTs update the other four rows and preserve both
physical pads consumed by the first strict H check. -/
theorem targetCCZHadamardPrelude_reads {v ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v 6 1 ambient roster) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) :
    (P.readKeys (P.applyOpening 0 s) 0 = P.readKeys s 0) ∧ (P.readKeys (P.applyOpening 0 s) 1 = P.readKeys s 1) := by
  have hAt (r : Fin 6) : P.readKeys (P.applyOpening 0 s) r =
      runAddressedCnotKeys id (cczUsePreludeKeyWord 0) (P.readKeys s) r :=
    s.writePads_live P.read P.readOrigin _ hLen r
  rw [hAt,hAt]
  exact cczUsePrelude_zero_measuredKeys (P.readKeys s)

/-- The actual placed Bell operand has the same two pads as the strict
grouped decoder on the selected original resource record. -/
theorem targetCCZHadamardReadKeys_eq {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) (g : Fin 4)
    (selected : Fin 3 → Bool) (decoded : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let stage := cczUseOpenHadamard g
    let original := targetCCZOriginalUsePads tracks selected key
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let prepared := if g = 0 then P.applyOpening stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
    let b : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc),
      targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
        targetCCZAlignedBoundaryKeys split tracks π decoded (originalNativeUseKeys original) stage.castSucc
          (useWire (Fin.ofNat 6 r.val))) →
    targetCCZBankKey G fallback s (.inr (.hadamard g 0)) = key (.inr (.hadamard g 0)) →
    (P.readKeys prepared a,P.readKeys prepared b) =
      nativeUseGroupMeasuredPads split tracks π decoded (originalNativeUseKeys original) (originalNativeUseAux original) (.hadamard g) := by
  intro stage original P prepared a b hKnown hWorking hFresh
  have hPrep : (P.readKeys prepared a,P.readKeys prepared b) = (P.readKeys s a,P.readKeys s b) := by
    fin_cases g
    · exact Prod.ext (targetCCZHadamardPrelude_reads P s hLen).1 (targetCCZHadamardPrelude_reads P s hLen).2
    · rfl
    · rfl
    · rfl
  rw [hPrep]
  unfold P
  rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown]
  rw [targetCCZBankKey_read,targetCCZBankKey_read,targetCCZLocalBank_readRole,targetCCZLocalBank_readRole]
  rw [show targetCCZReadAddress split tracks selected stage a = _ from targetCCZHadamardRead_working split tracks selected g]
  rw [show targetCCZReadAddress split tracks selected stage b = _ from targetCCZHadamardRead_first split tracks selected g,hFresh]
  change (targetCCZNativeWorkingKeys G fallback s selected stage.castSucc (targetCCZHadamardSite g),_) = _
  rw [hWorking]
  have hi : Fin.ofNat 6 (targetCCZHadamardSite g).val = (![5,1,1,2] : Fin 4 → Fin 6) g := by fin_cases g <;> rfl
  rw [hi,targetCCZHadamardPreKey_eq]
  apply Prod.ext
  · rfl
  · change key (.inr (.hadamard g 0)) = (originalNativeUseAux original).1 g
    rw [show originalNativeUseAux original = _ from targetCCZOriginalUsePads_aux tracks selected key]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPadAcceptance


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

/-- The original clipped H reply passes exactly the decoder fibre indexed
by the consumed part of the original pad tape. -/
theorem targetHadamardOriginalPadEquiv_accept {n reports : ℕ} (v cap : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel)
    (old : Fin n → Report v × Report v) (first second : Report v × Report v)
    (raw : Qubits reports) (hWidth : 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length) :
    let pads := targetHadamardOriginalPadEquiv v π i b (old,first,second)
    targetHadamardNativeSelector v cap raw + pads.2.1 ∈ strictBellWords v 1 π (fun _ => b) ↔
      (if 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
        decodeBell v π (padComponents _ (old i)) (padComponents _ first)
          (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0)
        else none) = some b := by
  dsimp only
  rw [targetHadamardOriginalPadEquiv_measured,if_pos hWidth]
  exact targetHadamardNativeSelector_accept v cap raw π (padComponents _ (old i)) (padComponents _ first) b

private theorem cvqcPrivate15_nativeGroupAt (s : Fin 10) : nativeUseLayerGroup s = nativeUseGroupEquiv s :=
  congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt))

private theorem cvqcPrivate15_nativeUseRawGroup_accept_congr (v : ℕ) (g : NativeUseGroup)
    (π : Equiv.Perm (Positions v)) (a b : UseRawRecord v) (d : UseDecodedRecord) (p : g.measuredPads v)
    (h : nativeUseRawGroupEquiv v a g = nativeUseRawGroupEquiv v b g) :
    g.verifierAccepts v π a d p ↔ g.verifierAccepts v π b d p := by
  cases g with
  | hadamard j =>
    change packBellWords v 1 (fun _ => a.1 j) = packBellWords v 1 (fun _ => b.1 j) at h
    have hh := congrFun ((packBellWords v 1).injective h) 0
    change (decodeBell v π p.1 p.2 (a.1 j) = some (d.1 j)) ↔
      (decodeBell v π p.1 p.2 (b.1 j) = some (d.1 j))
    rw [hh]
  | controlled j =>
    change packBellWords v 8 (a.2.1 j) = packBellWords v 8 (b.2.1 j) at h
    have hh := (packBellWords v 8).injective h
    change (decodeBellPairs v 8 π p.1 p.2 (a.2.1 j) = some (d.2.1 j)) ↔
      (decodeBellPairs v 8 π p.1 p.2 (b.2.1 j) = some (d.2.1 j))
    rw [hh]
  | direct j =>
    change useReportWord v (a.2.2 j) = useReportWord v (b.2.2 j) at h
    have hh := (useReportWord v).injective h
    change (if j = 0 then MeasurementBasis.x else .z).decode v π p (a.2.2 j) = some (useDecodedBit d.2.2 j) ↔
      (if j = 0 then MeasurementBasis.x else .z).decode v π p (b.2.2 j) = some (useDecodedBit d.2.2 j)
    rw [hh]

/-- Extract the ten original clipped reply words into their grouped CCZ
record, allowing the arbitrary prover's readout width to vary by stage. -/
noncomputable def targetCCZNativeRawTape (v cap : ℕ) (width : Fin 10 → ℕ)
    (raw : ∀ s, Qubits (width s)) : UseRawRecord v :=
  (nativeUseRawGroupEquiv v).symm fun g => targetCCZGroupNativeSelector v g cap (raw (nativeUseGroupEquiv.symm g))

/-- Every group in the full record is the public selector at its original
chronological cut. Extra bytes stay in the original physical response. -/
theorem targetCCZNativeRawTape_group (v cap : ℕ) (width : Fin 10 → ℕ)
    (raw : ∀ s, Qubits (width s)) (s : Fin 10) :
    nativeUseRawGroupEquiv v (targetCCZNativeRawTape v cap width raw) (nativeUseLayerGroup s) =
      targetCCZGroupNativeSelector v (nativeUseLayerGroup s) cap (raw s) := by
  unfold targetCCZNativeRawTape
  rw [Equiv.apply_symm_apply]
  have hs : nativeUseGroupEquiv.symm (nativeUseLayerGroup s) = s := by
    rw [cvqcPrivate15_nativeGroupAt,Equiv.symm_apply_apply]
  rw [hs]

/-- The strict decoder of a literal ten-reply record is exactly the
product of shifted word memberships in the original pad coordinates. -/
theorem targetCCZPadCut_accept {n v : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (keys : Fin n → Report v × Report v)
    (p : OriginalUsePads v) (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = keys (select i))
    (cap : ℕ) (width : Fin 10 → ℕ) (raw : ∀ s, Qubits (width s)) :
    let tape := targetCCZNativeRawTape v cap width raw
    let pads := (targetCCZPadCut select split tracks π b).reindex (keys,(fun j => p.1 j.val),p.2)
    decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p) tape = some b ↔
      ∀ s : Fin 10, let g := nativeUseLayerGroup s
        targetCCZGroupNativeSelector v g cap (raw s) + (pads.2.1 s).1 ∈ nativeUseGroupAcceptSet v π b g := by
  intro tape pads
  let check (g : NativeUseGroup) := g.verifierAccepts v π tape b
    (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p) g)
  have hGroup (s : Fin 10) : let g := nativeUseLayerGroup s
      (targetCCZGroupNativeSelector v g cap (raw s) + (pads.2.1 s).1 ∈ nativeUseGroupAcceptSet v π b g) ↔ check g := by
    dsimp only
    let g := nativeUseLayerGroup s
    let localPads := nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p) g
    have h := targetCCZPadCut_measured select split tracks π b keys p hData s
    dsimp only at h
    change (targetCCZGroupNativeSelector v g cap (raw s) + (pads.2.1 s).1 ∈ nativeUseGroupAcceptSet v π b g) ↔ check g
    rw [show pads.2.1 s = g.physicalWordPad v localPads from h]
    refine (targetCCZGroupNativeSelector_accept v cap g split tracks π (raw s) b localPads).trans ?_
    apply cvqcPrivate15_nativeUseRawGroup_accept_congr
    exact (targetCCZNativeRawTape_group v cap width raw s).symm
  rw [decodeNativeUse_eq_some_iff_groups]
  change (∀ g, check g) ↔ _
  constructor
  · intro h s
    exact (hGroup s).2 (h _)
  · intro h g
    have he : nativeUseLayerGroup (nativeUseGroupEquiv.symm g : Fin 10) = g :=
      (cvqcPrivate15_nativeGroupAt _).trans (nativeUseGroupEquiv.apply_symm_apply _)
    exact he ▸ (hGroup (nativeUseGroupEquiv.symm g)).1 (h _)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetRuntimePair


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing NativeEvalProgram HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate16_protocolThroughTargetSizes_polytime (P : ℕ → TargetCircuit → Prover)
    {bounds : Str → Str} (hBounds : PolyTimeComputable bounds)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (P lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input (![ (P lam C).n,protocolFourGateSlots lam C,
        protocolFourReportSlots lam C,protocolThroughTargetRounds lam C] : Fin 4 → ℕ) := by
  obtain ⟨count,hCount,hc⟩ := protocolThroughTargetRounds_polytime
  refine ⟨fun w => bounds w ++ selfDelim (count w),hBounds.append (StringTransducers.selfDelim_polytime.comp hCount),?_⟩
  intro lam C
  change bounds (commonInput lam C) ++ selfDelim (count (commonInput lam C)) = _
  rw [hBoundsAt,hc]
  simp [input,tup,List.append_assoc]

/-- Append Section 11 to the accepted Section 10 pair. The shared Eval
interpreter uses the original persistent data core, and the verifier
uses the same private tape and clipped transcript as the accepted prior. -/
theorem protocolAppendTargetRuntimePair {prior : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    (hPrefix : prior.IsPPT) (hPrep : IsQPTProver Pprep) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {bounds next : Str → Str} {finish : Str → Option Str} (hBounds : PolyTimeComputable bounds)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hPrefixRounds : ∀ lam C, prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C)
    (hNext : PolyTimeComputable next) (hFinish : PolyTimeComputable (fun w => encOpt (finish w))) :
    ∃ (V : ClassicalVerifier) (P : ℕ → TargetCircuit → Prover),
      V.IsPPT ∧ IsQPTProver P ∧ V.msgBound = prior.msgBound ∧ V.coinLen = prior.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = prior.rounds x+(targetReadRounds lam C).length ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let accepted := (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome
        V.next view = (if tr.length < prior.rounds x then prior.next (prior.view x tape tr)
          else if accepted then next view else []) ∧
        V.output view = if accepted then finish view else none := by
  obtain ⟨count,hCount,hc⟩ := targetReadRoundCount_polytime
  let extra (x : Str) := (count x).length
  have hExtra : PolyTimeComputable (fun x => unary (extra x)) := unaryLength_polytime.comp hCount
  have hExtraAt (lam : ℕ) (C : TargetCircuit) : extra (commonInput lam C) = (targetReadRounds lam C).length := by
    change (count (commonInput lam C)).length = _
    rw [hc]
    exact List.length_replicate
  obtain ⟨V,hV,hMsg,hCoin,hRounds,hAt⟩ := verifierAppendSuffix_polytime hPrefix hNext hFinish hExtra
  let initial (lam : ℕ) (C : TargetCircuit) := (Pprep lam C).appendDisclosure
  have hInitial : IsQPTProver initial := Prover.appendDisclosure_qpt Pprep hPrep
  let Q (lam : ℕ) (C : TargetCircuit) := appendSharedPipeline M.toTM2ComputableAux (initial lam C)
    (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
    (protocolThroughTargetRounds lam C)
  have hQ : IsQPTProver Q := by
    exact appendSharedEvalPipeline_qpt M initial hInitial protocolFourGateSlots protocolFourReportSlots
      protocolThroughTargetRounds (cvqcPrivate16_protocolThroughTargetSizes_polytime Pprep hBounds hBoundsAt)
  refine ⟨V,Q,hV,hQ,hMsg,hCoin,?_,hAt⟩
  intro lam C x
  have hR : V.rounds x = prior.rounds x+(targetReadRounds lam C).length :=
    (hRounds x).trans (congrArg (prior.rounds x + ·) (hExtraAt lam C))
  refine ⟨hR,?_,rfl⟩
  let d := sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
  have hData : d.data = (initial lam C).n := rfl
  have hLen : (Q lam C).steps.length = (initial lam C).steps.length+protocolThroughTargetRounds lam C :=
    appendSharedPipeline_rounds M.toTM2ComputableAux (initial lam C) d hData (protocolThroughTargetRounds lam C)
  have hDisc : (initial lam C).steps.length = (Pprep lam C).steps.length+1 := Prover.appendDisclosure_rounds _
  rw [hLen,hDisc,protocolThroughTargetRounds,hR,hPrefixRounds]
  omega

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalTranscript


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open TrapCode Distillation TriorthogonalCCZ

/-- The first terminal measurement follows the complete compiled target
word, at the actual global transcript offset. -/
def protocolTargetTerminalStart (start lam : ℕ) (C : TargetCircuit) : ℕ :=
  start+targetReadGateStart lam C (compiledTargetWord lam C).length

/-- The terminal output start is computed from the same literal protocol
prefix and expanded target schedule that selected the public commands. -/
theorem protocolTargetTerminalStart_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ start lam C, f (tup [commonInput lam C,unary start]) = unary (protocolTargetTerminalStart start lam C) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨gateStart,hGateStart,hg⟩ := targetReadGateStart_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let len (w : Str) := unary (tags (compile w)).length
  have hLen : PolyTimeComputable len := unaryLength_polytime.comp (hTags.comp hCompile)
  let offset (w : Str) := gateStart (tup [field 0 w,len (field 0 w)])
  have hOffset : PolyTimeComputable offset := hGateStart.comp ((hField 0).tup2 (hLen.comp (hField 0)))
  refine ⟨fun w => field 1 w ++ offset w,(hField 1).append hOffset,?_⟩
  intro start lam C
  let x := commonInput lam C
  let w := tup [x,unary start]
  have hAt : len x = unary (compiledTargetWord lam C).length := by
    change unary (tags (compile x)).length = _
    rw [show compile x = PhysicalEmitter.encodeWord (compiledTargetWord lam C) from hc lam C,ht,List.length_map]
  change field 1 w ++ gateStart (tup [field 0 w,len (field 0 w)]) = _
  rw [show field 1 w = unary start from hF 1 ![x,unary start],show field 0 w = x from hF 0 ![x,unary start],hAt,
    show gateStart (tup [x,unary (compiledTargetWord lam C).length]) = _ from hg lam C _ le_rfl]
  exact (List.replicate_add _ _ true).symm

theorem terminalOutputCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (targetTerminalWires lam C).length := by
  obtain ⟨outputs,hOutputs,ho⟩ := targetTerminalWires_polytime
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨count ∘ outputs,hCount.comp hOutputs,?_⟩
  intro lam C
  change count (outputs (commonInput lam C)) = _
  rw [ho,wireList,hc,← List.length_map (f := fun i : Fin (ambientWidth C.n (targetTicketBits lam C)) => unary i.val)]
  generalize (List.map (fun j : Fin (ambientWidth C.n (targetTicketBits lam C)) => unary j.val) (targetTerminalWires lam C)) = fields
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons,ih,show one w = [true] by simp [one,StringTransducers.rewriteBits]]
    rfl

/-- Complete terminal output law from the original clipped transcript.
Each answer checks the actual packet key, and the final decision depends
only on the authentication flags. -/
theorem targetTerminalTranscriptOutput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (start : ℕ) (π : Equiv.Perm (Positions v))
      (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin ambient)
      (key : Fin (targetTerminalWires lam C).length → Pad (Positions v))
      (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
      (hRounds : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length),
      (∀ i : Fin (targetTerminalWires lam C).length,
        live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (key i)) →
      let raw (i : Fin (targetTerminalWires lam C).length) :=
        (tr[protocolTargetTerminalStart start lam C+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound (commonInput lam C))
      let answers := List.ofFn fun i => if 3*7^v ≤ (raw i).length then
        MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
      else none
      f (tup [V.view (commonInput lam C) tape tr,unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),tup live,unary start]) =
        encOpt (targetTerminalOutput answers) := by
  obtain ⟨reply,hReply,hr⟩ := targetTerminalLiveReply_polytime
  obtain ⟨decision,hDecision,hd⟩ := targetTerminalOutput_polytime
  obtain ⟨offset,hOffset,hs⟩ := protocolTargetTerminalStart_polytime
  obtain ⟨count,hCount,hc⟩ := terminalOutputCount_polytime
  obtain ⟨raw,hRaw,hRawAt⟩ := verifierClippedReply_polytime
  obtain ⟨common,hCommon,hCommonAt⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let cell j := field j ∘ pair 0
  have hCell (j : Fin 5) : PolyTimeComputable (cell j) := (hField j).comp (hPair 0)
  let publicInput := common ∘ cell 0
  have hPublicInput : PolyTimeComputable publicInput := hCommon.comp (hCell 0)
  let absolute (w : Str) := offset (tup [publicInput w,cell 4 w]) ++ pair 1 w
  have hAbsolute : PolyTimeComputable absolute := (hOffset.comp (hPublicInput.tup2 (hCell 4))).append (hPair 1)
  let rawReply (w : Str) := raw (tup [cell 0 w,absolute w])
  have hRawReply : PolyTimeComputable rawReply := hRaw.comp ((hCell 0).tup2 hAbsolute)
  let req (w : Str) := tup [tup [publicInput w,pair 1 w],cell 3 w]
  have hReq : PolyTimeComputable req := (hPublicInput.tup2 (hPair 1)).tup2 (hCell 3)
  let args (w : Str) := tup [req w,cell 1 w,cell 2 w,rawReply w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [req,cell 1,cell 2,rawReply]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hReq | exact hCell _ | exact hRawReply
  let row := selfDelim ∘ reply ∘ args
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hReply.comp hArgs)
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hRow
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun x => [x]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  let number := count ∘ common ∘ field 0
  have hNumber : PolyTimeComputable number := hCount.comp (hCommon.comp (hField 0))
  refine ⟨fun w => decision (loop (tup [w,number w])),hDecision.comp (hLoop.comp (hIdentity.tup2 hNumber)),?_⟩
  intro v ambient V lam C tape tr start π live place key hLive hRounds hAt rawAt answers
  let x := commonInput lam C
  let view := V.view x tape tr
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let cells : Fin 5 → Str := ![view,unary (7^v),perm,tup live,unary start]
  let w := tup (List.ofFn cells)
  let clipped := tup (tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)])
  have hView : common view = x := hCommonAt ![x,tape,clipped]
  let n := (targetTerminalWires lam C).length
  let answer (i : Fin n) := if 3*7^v ≤ (rawAt i).length then
    MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (rawAt i).getD j.val false) 0)
    else none
  have hAnswers : answers = List.ofFn answer := rfl
  have hCount' : number w = unary n := by
    change count (common (field 0 w)) = _
    rw [show field 0 w = view from hF 0 cells,hView]
    exact hc lam C
  have hRow' (i : Fin n) : row (tup [w,unary i.val]) = selfDelim (encOptBool (answer i)) := by
    let p := tup [w,unary i.val]
    have hCellAt (j : Fin 5) : cell j p = cells j := (congrArg (field j) (hP 0 ![w,unary i.val])).trans (hF j cells)
    have hOrdinal : pair 1 p = unary i.val := hP 1 ![w,unary i.val]
    have hx : publicInput p = x := (congrArg common (hCellAt 0)).trans hView
    let base := protocolTargetTerminalStart start lam C
    have hAbs : absolute p = unary (base+i.val) := by
      change offset (tup [publicInput p,cell 4 p]) ++ pair 1 p = _
      rw [hx,show cell 4 p = unary start from hCellAt 4,show offset (tup [x,unary start]) = unary base from hs start lam C,hOrdinal]
      exact (List.replicate_add _ _ true).symm
    have hRaw' : rawReply p = rawAt i := by
      change raw (tup [cell 0 p,absolute p]) = _
      rw [show cell 0 p = view from hCellAt 0,hAbs]
      exact hRawAt V x tape tr ⟨base+i.val,by have := i.isLt; omega⟩
    have hArgs' : args p = tup [tup [tup [x,unary i.val],tup live],unary (7^v),perm,rawAt i] := by
      change tup [tup [tup [publicInput p,pair 1 p],cell 3 p],cell 1 p,cell 2 p,rawReply p] = _
      rw [hx,hOrdinal,hCellAt,hCellAt,hCellAt,hRaw']
      rfl
    change selfDelim (reply (args p)) = _
    rw [hArgs',hr lam C i (place i) (key i) π live (rawAt i) (hLive i) (hAt i)]
    unfold answer
    split <;> rfl
  change decision (loop (tup [w,number w])) = _
  rw [hCount',hl,← TicketRows.finRange_values,List.flatMap_map]
  have hall : (List.finRange n).flatMap (fun i => row (tup [w,unary i.val])) = tup (answers.map encOptBool) := by
    rw [hAnswers,List.ofFn_eq_map]
    simp only [tup,List.flatMap_map]
    exact List.flatMap_congr (fun i _ => hRow' i)
  rw [hall,hd]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetViewCallbacks


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1850000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Interpret an authenticated verifier response as a string option. The
first bit is the decision; the remaining bits are the actual payload. -/
def targetVerifierOption (w : Str) : Option Str :=
  if w.head?.getD false then some (w.drop 1) else none

@[simp] theorem targetVerifierOption_encOpt (s : Option Str) : targetVerifierOption (encOpt s) = s := by
  cases s <;> rfl

/-- Normalize an arbitrary byte-output callback to the canonical option
encoding used by the verifier interface. -/
theorem targetVerifierOption_polytime : PolyTimeComputable (fun w : Str => encOpt (targetVerifierOption w)) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let read (w : Str) := unary (w.head?.getD false).toNat
  let keep (s : Option Bool) (b : Bool) := s.or (some b)
  have hRead : PolyTimeComputable read := by
    have hFold (w : Str) (s : Option Bool) : w.foldl keep s = s.or w.head? := by
      induction w generalizing s with
      | nil => cases s <;> rfl
      | cons b ws ih => rw [List.foldl_cons,ih]; cases s <;> rfl
    have e : (fun w : Str => unary ((w.foldl keep none).getD false).toNat) = read := by
      funext w
      rw [hFold]
      rfl
    exact e ▸ FiniteStateReadout.polytime keep (fun s => unary (s.getD false).toNat) none
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  have he : (fun w => lookup (tup [read w,tup [reject w,identity w]])) = fun w => encOpt (targetVerifierOption w) := by
    funext w
    have hR : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
    have hI : identity w = w := by simp [identity,StringTransducers.rewriteBits,List.flatMap_singleton']
    change lookup (tup [read w,tup [reject w,identity w]]) = _
    rw [hR,hI]
    cases w with
    | nil =>
      change lookup (tup [unary 0,tup [[false],[]]]) = [false]
      rw [hl _ 0 (by simp)]
      rfl
    | cons b tail =>
      cases b with
      | false =>
        change lookup (tup [unary 0,tup [[false],false::tail]]) = [false]
        rw [hl _ 0 (by simp)]
        rfl
      | true =>
        change lookup (tup [unary 1,tup [[false],true::tail]]) = true::tail
        rw [hl _ 1 (by simp)]
        rfl
  exact he ▸ hLookup.comp (hRead.tup2 (hReject.tup2 hIdentity))

/-- Select and dispatch the literal target command from the original
clipped view. The supplied clock is the actual accepted prefix's round
count. Reading a rejected live state emits no further command. -/
theorem targetNextFromView_polytime {start : Str → ℕ}
    (hStart : PolyTimeComputable (fun x => unary (start x))) {live : Str → Option Str}
    (hLive : PolyTimeComputable (fun view => encOpt (live view))) {hadamard ccz z : Str → Str}
    (hH : PolyTimeComputable hadamard) (hC : PolyTimeComputable ccz) (hZ : PolyTimeComputable z) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (i : Fin (targetReadRounds lam C).length),
        i.val = tr.length-start (commonInput lam C) →
        f (V.view (commonInput lam C) tape tr) =
          ((live (V.view (commonInput lam C) tape tr)).map fun state =>
            TargetReadRound.dispatch hadamard ccz z (targetReadRounds lam C)[i]
              (tup [V.view (commonInput lam C) tape tr,state])).getD [] := by
  obtain ⟨round,hRound,hr⟩ := targetReadRoundAt_polytime
  obtain ⟨dispatch,hDispatch,hd⟩ := TargetReadRound.dispatch_polytime hH hC hZ
  obtain ⟨length,hLength,hl⟩ := verifierTranscriptLength_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨tail,hTail,ht⟩ := dropLeadingBit_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let index (w : Str) := subtract (tup [length w,unary (start (common w))])
  have hIndex : PolyTimeComputable index := hSubtract.comp (hLength.tup2 (hStart.comp hCommon))
  let selected (w : Str) := round (tup [common (pair 0 w),index (pair 0 w)])
  have hSelected : PolyTimeComputable selected := hRound.comp (((hCommon.comp (hPair 0))).tup2 (hIndex.comp (hPair 0)))
  let step (w : Str) := true :: dispatch (tup [selected w,w])
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact h ▸ StringTransducers.rewriteBits_polytime ..
  have hStep : PolyTimeComputable step := (StringTransducers.prepend_polytime [true]).comp
    (hDispatch.comp (hSelected.tup2 hIdentity))
  obtain ⟨run,hRun,he⟩ := nativeVerifierStateBind_polytime hStep
  refine ⟨fun w => tail (run (tup [w,encOpt (live w)])),hTail.comp (hRun.comp (hIdentity.tup2 hLive)),?_⟩
  intro V lam C tape tr i hIndexAt
  let x := commonInput lam C
  let view := V.view x tape tr
  let clipped := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have hX : common view = x := hc ![x,tape,clipped]
  have hI : index view = unary i.val := by
    change subtract (tup [length view,unary (start (common view))]) = _
    rw [hX,show length view = unary tr.length from hl V x tape tr,hIndexAt]
    exact hs ![tr.length,start x]
  change tail (run (tup [view,encOpt (live view)])) = _
  rw [he]
  cases live view with
  | none => exact ht false []
  | some state =>
    let w := tup [view,state]
    have hHead : pair 0 w = view := hP 0 ![view,state]
    have hChosen : selected w = (targetReadRounds lam C)[i].code := by
      change round (tup [common (pair 0 w),index (pair 0 w)]) = _
      rw [hHead,hX,hI]
      exact hr lam C i
    change tail (true :: dispatch (tup [selected w,w])) = _
    rw [ht,hChosen,hd]
    rfl

/-- Bind terminal output to the same authenticated live state used by
the commands, including rejection before terminal decoding. -/
theorem targetFinishFromView_polytime {live : Str → Option Str} {output : Str → Str → Option Str}
    (hLive : PolyTimeComputable (fun view => encOpt (live view)))
    (hOutput : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ view state,
      f (tup [view,state]) = encOpt (output view state)) :
    PolyTimeComputable (fun view => encOpt ((live view).bind (output view))) := by
  obtain ⟨out,hOut,ho⟩ := hOutput
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hOut
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact h ▸ StringTransducers.rewriteBits_polytime ..
  have he : (fun w => bind (tup [w,encOpt (live w)])) = fun w => encOpt ((live w).bind (output w)) := by
    funext w
    rw [hb]
    cases live w with
    | none => rfl
    | some s => exact ho w s
  exact he ▸ hBind.comp (hIdentity.tup2 hLive)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZControlledKeys


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

private theorem cvqcPrivate19_controlledEndpoint_left (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : Fin 8) :
    controlledEndpointEquiv split tracks (.inl (j,false)) =
      match split j with
      | .inl k => if (tracks k).1 then .inr (.inr (tracks k).2) else .inl (tracks k).2
      | .inr k => .inr (.inl ((true,tracks k),1)) := by
  obtain ⟨p,rfl⟩ := split.symm.surjective j
  cases p with
  | inl k =>
    rw [Equiv.apply_symm_apply]
    change ((match split (split.symm (.inl k)) with
      | .inl i => let (b,t) := tracks i; if b then .inr (.inr t) else .inl t
      | .inr i => .inr (.inl ((true,tracks i),1))) : OrderedControlledEndpoint) = _
    rw [Equiv.apply_symm_apply]
  | inr k =>
    rw [Equiv.apply_symm_apply]
    change ((match split (split.symm (.inr k)) with
      | .inl i => let (b,t) := tracks i; if b then .inr (.inr t) else .inl t
      | .inr i => .inr (.inl ((true,tracks i),1))) : OrderedControlledEndpoint) = _
    rw [Equiv.apply_symm_apply]

private theorem cvqcPrivate19_controlledEndpoint_right (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : Fin 8) :
    controlledEndpointEquiv split tracks (.inl (j,true)) =
      match split j with
      | .inl k => .inr (.inl ((true,tracks k),0))
      | .inr k => .inr (.inl ((false,tracks k),0)) := rfl

private theorem cvqcPrivate19_controlledUseRole_rawIndex (g : Fin 3) (j : Fin 8) (b : Bool) :
    finCongr (cczControlledReads g) (bellReadAddressPair j (finTwoEquiv.symm b)) =
      cczUseControlledRoleIndex g (j,b) := by
  fin_cases g <;> cases b <;> apply Fin.ext <;> rfl

/-- The sixteen keys consumed by a controlled target cut are the exact
working pads and original selected-member auxiliaries of the strict decoder. -/
theorem targetCCZControlledReadKeys_eq {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (g : Fin 3) (selected : Fin 3 → Bool) (equations : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let stage := cczUseControlCut g
    let original := targetCCZOriginalUsePads tracks selected key
    let working := nativeUseBoundaryWorkingKeys split tracks π original equations stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let read := P.readKeys s ∘ finCongr (cczControlledReads g)
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    targetCCZNativeWorkingKeys G fallback s selected stage.castSucc = working →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = key (.inr p)) →
    ((fun j => read (bellReadAddressPair j 0)),(fun j => read (bellReadAddressPair j 1))) =
      nativeUseGroupMeasuredPads split tracks π equations (originalNativeUseKeys original) (originalNativeUseAux original)
        (.controlled g) := by
  intro stage original working P read hKnown hWorking hFresh
  have hRole (j : Fin 8) (b : Bool) : read (bellReadAddressPair j (finTwoEquiv.symm b)) =
      match controlledEndpointEquiv split tracks (.inl (j,b)) with
      | .inl r => working (nativeUseControlledWorkingSite g r)
      | .inr (.inl e) => key (.inr (.gadget g ((selected g,e.1),e.2)))
      | .inr (.inr r) => key (.inr (.lower g r)) := by
    change P.readKeys s (finCongr (cczControlledReads g) (bellReadAddressPair j (finTwoEquiv.symm b))) = _
    rw [cvqcPrivate19_controlledUseRole_rawIndex]
    unfold P
    rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown,targetCCZBankKey_read,
      nativeLocalUseRole_controlled]
    rcases controlledEndpointEquiv split tracks (.inl (j,b)) with r | (e | r)
    · exact congrFun hWorking (nativeUseControlledWorkingSite g r)
    · exact hFresh (.gadget g ((selected g,e.1),e.2)) le_rfl
    · exact hFresh (.lower g r) le_rfl
  let pre := nativeUsePreGroupKeys split tracks π equations (originalNativeUseKeys original) (.controlled g)
  have hData (r : Fin 2) : working (nativeUseControlledWorkingSite g r) =
      pre (useWire (![![0,1],![0,2],![1,2]] g r)) := by
    fin_cases g <;> fin_cases r <;> rfl
  change (_,_) = nativeControlledReadKeys split tracks ((originalNativeUseAux original).2 g) pre
    (![0,0,1] g) (![1,2,2] g)
  rw [show originalNativeUseAux original = _ from targetCCZOriginalUsePads_aux tracks selected key]
  apply Prod.ext
  · funext j
    change read (bellReadAddressPair j 0) = _
    rw [show read (bellReadAddressPair j 0) = _ from hRole j false,cvqcPrivate19_controlledEndpoint_left]
    cases hs : split j with
    | inl k =>
      simp only [nativeControlledReadKeys,hs]
      cases hb : (tracks k).1
      · simp only [Bool.false_eq_true,if_false,hData]
        have he (r : Fin 2) : (![![0,1],![0,2],![1,2]] g r : Fin 6) = ![![0,0,1] g,![1,2,2] g] r := by
          fin_cases g <;> fin_cases r <;> rfl
        rw [he]
      · simp only [if_true]
    | inr k => simp only [nativeControlledReadKeys,hs]
  · funext j
    change read (bellReadAddressPair j 1) = _
    rw [show read (bellReadAddressPair j 1) = _ from hRole j true,cvqcPrivate19_controlledEndpoint_right]
    cases hs : split j <;> simp only [nativeControlledReadKeys,hs]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZDirectKeys


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

def targetCCZDirectSite (g : Fin 3) : Fin (nativeUseWorkingCount ((![1,5,7] : Fin 3 → Fin 10) g).castSucc) :=
  ⟨(![5,4,3] : Fin 3 → ℕ) g,by fin_cases g <;> decide⟩

theorem targetCCZDirectRead_working (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (g : Fin 3) :
    let stage : Fin 10 := ![1,5,7] g
    targetCCZReadAddress split tracks selected stage ⟨0,cczDirectReads g⟩ =
      targetCCZLocalBank (useBankWorkingRole selected stage.castSucc (targetCCZDirectSite g)) := by
  intro stage
  let site := targetCCZDirectSite g
  let i := site.castLE (show nativeUseWorkingCount stage.castSucc ≤ 6 from by fin_cases g <;> decide)
  have hRole : cczUseReadRole split tracks 0 stage ⟨0,cczDirectReads g⟩ = useActiveAddress 0 stage i := by
    fin_cases g <;> rfl
  change Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks 0 stage _)) =
      targetCCZLocalBank (useBankWorkingRole selected stage.castSucc site)
  rw [hRole,useWorkingRole_eq_active,targetCCZLocalBank_apply]
  congr 1

private theorem cvqcPrivate20_targetCCZDirectRead_firstTarget (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) :
    targetCCZReadAddress split tracks selected 1 (1 : Fin 2) =
      targetCCZLocalBank (useBankWorkingRole selected (1 : Fin 10).castSucc (2 : Fin 6)) := rfl

private theorem cvqcPrivate20_targetCCZDirectPrelude_read {v ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v 2 0 ambient roster) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) :
    P.readKeys (P.applyOpening 1 s) 0 = (cnotPadUpdate (P.readKeys s 0) (P.readKeys s 1)).1 := by
  have hAt : P.readKeys (P.applyOpening 1 s) 0 =
      runAddressedCnotKeys id (cczUsePreludeKeyWord 1) (P.readKeys s) (0 : Fin 2) :=
    s.writePads_live P.read P.readOrigin _ hLen 0
  exact hAt.trans (cczUsePrelude_one_measuredKey (P.readKeys s)).1

/-- Each direct target read consumes the same current pad as the ideal
grouped strict decoder, including its first physical CNOT prelude. -/
theorem targetCCZDirectReadKeys_eq {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) (g : Fin 3)
    (selected : Fin 3 → Bool) (decoded : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let stage : Fin 10 := ![1,5,7] g
    let original := targetCCZOriginalUsePads tracks selected key
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let prepared := if g = 0 then P.applyOpening stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,cczDirectReads g⟩
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc),
      targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
        targetCCZAlignedBoundaryKeys split tracks π decoded (originalNativeUseKeys original) stage.castSucc
          (useWire (Fin.ofNat 6 r.val))) →
    P.readKeys prepared a =
      nativeUseGroupMeasuredPads split tracks π decoded (originalNativeUseKeys original) (originalNativeUseAux original) (.direct g) := by
  intro stage original P prepared a hKnown hWorking
  let p := originalNativeUseKeys original
  let working (i : Fin 6) := targetCCZAlignedBoundaryKeys split tracks π decoded p stage.castSucc (useWire i)
  have hLeft : P.readKeys s a = working (Fin.natAdd 3 g.rev) := by
    unfold P
    rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown,targetCCZBankKey_read,
      targetCCZLocalBank_readRole]
    rw [show targetCCZReadAddress split tracks selected stage a = _ from targetCCZDirectRead_working split tracks selected g]
    change targetCCZNativeWorkingKeys G fallback s selected stage.castSucc (targetCCZDirectSite g) = _
    rw [hWorking]
    have hi : Fin.ofNat 6 (targetCCZDirectSite g).val = Fin.natAdd 3 g.rev := by fin_cases g <;> rfl
    rw [hi]
  fin_cases g
  · let P₁ := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) 1
    let t : Fin (cczUseReadRoleCount 1) := ⟨1,by decide⟩
    have hRight : P₁.readKeys s t = working 2 := by
      unfold P₁
      rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected 1 hKnown,targetCCZBankKey_read,
        targetCCZLocalBank_readRole]
      change targetCCZBankKey G fallback s (targetCCZReadAddress split tracks selected 1 (1 : Fin 2)) = _
      rw [cvqcPrivate20_targetCCZDirectRead_firstTarget]
      exact hWorking (2 : Fin 6)
    trans (cnotPadUpdate (P₁.readKeys s (0 : Fin 2)) (P₁.readKeys s t)).1
    · exact cvqcPrivate20_targetCCZDirectPrelude_read P₁ s hLen
    · rw [show P₁.readKeys s (0 : Fin 2) = working 5 from hLeft,hRight]
      change (cnotPadUpdate (working 5) (working 2)).1 =
        useCNOTKeys 5 2 (by decide) (targetCCZAlignedBoundaryKeys split tracks π decoded p stage.castSucc) (useWire 5)
      rw [useCNOTKeys_left]
  · exact hLeft
  · exact hLeft

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCompleteCCZPads


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ
open QAlgorithms.Complexity
open scoped Classical

private abbrev cvqcPrivate21_TargetPadPair (v : ℕ) := Report v × Report v

/-- Original auxiliary packet index of one prepared target CCZ bank. -/
def targetCCZAuxPacketEquiv : TargetCCZAuxPacket ≃
    (Fin 4 × Fin 2) ⊕ ((Fin 3 × GadgetEndpoint 2) ⊕ (Fin 3 × Fin 2)) where
  toFun
    | .hadamard g r => .inl (g,r)
    | .gadget g r => .inr (.inl (g,r))
    | .lower g r => .inr (.inr (g,r))
  invFun
    | .inl (g,r) => .hadamard g r
    | .inr (.inl (g,r)) => .gadget g r
    | .inr (.inr (g,r)) => .lower g r
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨g,r⟩ | (⟨g,r⟩ | ⟨g,r⟩) <;> rfl

instance : Fintype TargetCCZAuxPacket := Fintype.ofEquiv _ targetCCZAuxPacketEquiv.symm

/-- One entry for each original fresh packet, including both gadget members.
The retained Section 10 magic keys precede the fresh auxiliary jobs. -/
abbrev TargetCCZPhysicalFreshPads (v : ℕ) :=
  (Fin 3 → Report v × Report v) × (TargetCCZAuxPacket → Report v × Report v)

/-- The pads of the member that was not opened, at all of its original
packet endpoints. -/
abbrev TargetCCZInactivePads (v : ℕ) := Fin 3 → GadgetMemberEndpoint 2 → Report v × Report v

private abbrev cvqcPrivate21_FreshSlot := {j : UsePadSlot // j ∉ Set.range targetCCZIncomingPadSlots}

private theorem cvqcPrivate21_fresh_inl_iff (i : Fin 6) : (Sum.inl i : UsePadSlot) ∉ Set.range targetCCZIncomingPadSlots ↔ i.val < 3 := by
  constructor
  · intro h
    by_contra hn
    apply h
    refine ⟨⟨i.val-3,by have hi := i.isLt; omega⟩,?_⟩
    apply congrArg Sum.inl
    apply Fin.ext
    change 3+(i.val-3) = i.val
    omega
  · intro h ⟨j,hj⟩
    have e := congrArg Fin.val (Sum.inl.inj hj)
    change 3+j.val = i.val at e
    omega

private def cvqcPrivate21_freshMagicSlot (j : Fin 3) : cvqcPrivate21_FreshSlot :=
  ⟨.inl (j.castAdd 3),(cvqcPrivate21_fresh_inl_iff _).2 j.isLt⟩

private def cvqcPrivate21_freshHadamardSlot (g : Fin 4) : cvqcPrivate21_FreshSlot :=
  ⟨.inr (.inl g),fun ⟨j,h⟩ => by
    change (Sum.inl (Fin.natAdd 3 j) : UsePadSlot) = Sum.inr (Sum.inl g) at h
    cases h⟩

private def cvqcPrivate21_freshGadgetSlot (g : Fin 3) (j : Fin 4) : cvqcPrivate21_FreshSlot :=
  ⟨.inr (.inr (g,j)),fun ⟨r,h⟩ => by
    change (Sum.inl (Fin.natAdd 3 r) : UsePadSlot) = Sum.inr (Sum.inr (g,j)) at h
    cases h⟩

private def cvqcPrivate21_takeTargetCCZFreshPads {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (bank : TargetCCZPhysicalFreshPads v) : targetCCZFreshPads v :=
  (fun ⟨j,h⟩ => match j with
     | .inl r => bank.1 ⟨r.val,(cvqcPrivate21_fresh_inl_iff r).1 h⟩
     | .inr (.inl g) => bank.2 (.hadamard g 1)
     | .inr (.inr (g,k)) => bank.2 (.gadget g ((selected g,false,tracks k),1)),
    fun g => bank.2 (.hadamard g 0),
    fun g => {
      lowerInput := fun r => bank.2 (.lower g r)
      firstLeft := fun j => bank.2 (.gadget g ((selected g,true,tracks j),0))
      firstRight := fun j => bank.2 (.gadget g ((selected g,true,tracks j),1))
      secondLeft := fun j => bank.2 (.gadget g ((selected g,false,tracks j),0)) })

private def cvqcPrivate21_takeTargetCCZInactivePads {v : ℕ} (selected : Fin 3 → Bool) (bank : TargetCCZPhysicalFreshPads v) :
    TargetCCZInactivePads v := fun g ((track,port),endpoint) =>
      bank.2 (.gadget g ((!(selected g),track,port),endpoint))

private def cvqcPrivate21_restoreTargetCCZFreshPads {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (p : targetCCZFreshPads v × TargetCCZInactivePads v) : TargetCCZPhysicalFreshPads v :=
  (fun j => p.1.1 (cvqcPrivate21_freshMagicSlot j), fun packet => match packet with
    | .hadamard g r => if r = 0 then p.1.2.1 g else p.1.1 (cvqcPrivate21_freshHadamardSlot g)
    | .lower g r => (p.1.2.2 g).lowerInput r
    | .gadget g ((m,track,port),endpoint) =>
      if m = selected g then
        let j := tracks.symm port
        if track then
          if endpoint = 0 then (p.1.2.2 g).firstLeft j else (p.1.2.2 g).firstRight j
        else
          if endpoint = 0 then (p.1.2.2 g).secondLeft j else p.1.1 (cvqcPrivate21_freshGadgetSlot g j)
      else p.2 g ((track,port),endpoint))

/-- Split exactly the original fresh prep keys into the chosen invocation
and the unopened member. This is a bijection for each fixed decoded
choice and fixed private order, hence does not condition the key law. -/
noncomputable def targetCCZPhysicalFreshPadEquiv (v : ℕ) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) : TargetCCZPhysicalFreshPads v ≃ targetCCZFreshPads v × TargetCCZInactivePads v where
  toFun bank := (cvqcPrivate21_takeTargetCCZFreshPads tracks selected bank,cvqcPrivate21_takeTargetCCZInactivePads selected bank)
  invFun := cvqcPrivate21_restoreTargetCCZFreshPads tracks selected
  left_inv bank := by
    refine Prod.ext ?_ ?_
    · rfl
    funext p
    rcases p with ⟨g,r⟩ | ⟨g,⟨⟨b,track,port⟩,endpoint⟩⟩ | ⟨g,r⟩
    · fin_cases r <;> rfl
    · by_cases hb : b = selected g
      · cases track <;> fin_cases endpoint <;> simp [cvqcPrivate21_takeTargetCCZFreshPads,cvqcPrivate21_restoreTargetCCZFreshPads,hb,cvqcPrivate21_freshGadgetSlot]
      · have hb' : (!(selected g)) = b := by cases b <;> cases h : selected g <;> simp_all
        simp [cvqcPrivate21_restoreTargetCCZFreshPads,cvqcPrivate21_takeTargetCCZInactivePads,hb,hb']
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · funext q
        rcases q with ⟨r | (g | ⟨g,j⟩),hq⟩
        · let r' : Fin 3 := ⟨r.val,(cvqcPrivate21_fresh_inl_iff r).1 hq⟩
          have h : cvqcPrivate21_freshMagicSlot r' = ⟨Sum.inl r,hq⟩ := by apply Subtype.ext; apply congrArg Sum.inl; exact Fin.ext rfl
          change p.1.1 (cvqcPrivate21_freshMagicSlot r') = _
          rw [h]
        · rfl
        · simp [cvqcPrivate21_takeTargetCCZFreshPads,cvqcPrivate21_restoreTargetCCZFreshPads,cvqcPrivate21_freshGadgetSlot]
      · apply Prod.ext
        · rfl
        · funext g
          apply ControlledUseAuxiliaryPads.ext
          · rfl
          · funext j
            simp [cvqcPrivate21_takeTargetCCZFreshPads,cvqcPrivate21_restoreTargetCCZFreshPads]
          · funext j
            simp [cvqcPrivate21_takeTargetCCZFreshPads,cvqcPrivate21_restoreTargetCCZFreshPads]
          · funext j
            simp [cvqcPrivate21_takeTargetCCZFreshPads,cvqcPrivate21_restoreTargetCCZFreshPads]
    · funext g e
      rcases e with ⟨⟨track,port⟩,endpoint⟩
      simp [cvqcPrivate21_takeTargetCCZInactivePads,cvqcPrivate21_restoreTargetCCZFreshPads]

/-- A literal CCZ gate reindexes all original prepared keys together.
The unopened member is carried unchanged into the spectator tape. -/
noncomputable def targetCCZCompletePadCut {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord) :
    TargetGatePadCut (Fin n → Report v × Report v) where
  Fresh := TargetCCZPhysicalFreshPads v
  Spent := (targetCCZPadCut select split tracks π b).Spent × TargetCCZInactivePads v
  freshFintype := inferInstance
  spentFintype := by
    letI : Fintype (TargetCCZInactivePads v) := Pi.instFintype
    exact @instFintypeProd _ _ (targetCCZPadCut select split tracks π b).spentFintype inferInstance
  reindex := ((Equiv.refl _).prodCongr (targetCCZPhysicalFreshPadEquiv v tracks
      (orderedNativeUseMembers (useDecodedBit b.2.2) order))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (((targetCCZPadCut select split tracks π b).reindex.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

/-- Read all fresh keys from their original physical bank positions. -/
def targetCCZPhysicalFreshPads {v : ℕ}
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) : TargetCCZPhysicalFreshPads v :=
  (fun j => (padComponents _).symm (key (.inl (j.castAdd 3))),
    fun p => (padComponents _).symm (key (.inr p)))

private theorem cvqcPrivate21_takeTargetCCZFreshPads_original {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let p := targetCCZOriginalUsePads tracks selected key
    cvqcPrivate21_takeTargetCCZFreshPads tracks selected (targetCCZPhysicalFreshPads key) = ((fun j => p.1 j.val),p.2) := by
  intro p
  apply Prod.ext
  · funext j
    rcases j with ⟨r | (g | ⟨g,k⟩),h⟩
    · have hr : (⟨r.val,(cvqcPrivate21_fresh_inl_iff r).1 h⟩ : Fin 3).castAdd 3 = r := Fin.ext rfl
      exact congrArg (fun i => (padComponents _).symm (key (.inl i))) hr
    · rfl
    · rfl
  · rfl

private theorem cvqcPrivate21_targetCCZOriginalUsePads_data {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (old : Fin n → cvqcPrivate21_TargetPadPair v)
    (hKey : ∀ j, key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (select j))) :
    ∀ j, (targetCCZOriginalUsePads tracks selected key).1 (targetCCZIncomingPadSlots j) = old (select j) := by
  intro j
  change (padComponents _).symm (key (.inl (Fin.natAdd 3 j))) = _
  rw [hKey,Equiv.symm_apply_apply]

/-- The occupied part of the complete reindexing is exactly the cut of
the original decoded resource member and the previous live data. -/
theorem targetCCZCompletePadCut_original {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (old : Fin n → cvqcPrivate21_TargetPadPair v) :
    let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) key
    let next := (targetCCZCompletePadCut select split tracks π order b).reindex (old,targetCCZPhysicalFreshPads key)
    (next.1,next.2.1) = (targetCCZPadCut select split tracks π b).reindex (old,(fun j => p.1 j.val),p.2) := by
  intro p next
  change (targetCCZPadCut select split tracks π b).reindex
    (old,cvqcPrivate21_takeTargetCCZFreshPads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order)
      (targetCCZPhysicalFreshPads key)) = _
  rw [cvqcPrivate21_takeTargetCCZFreshPads_original]

/-- The complete bijection carries the keys of the actual surviving
three working packets to their original logical wire positions. -/
theorem targetCCZCompletePadCut_live {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (old : Fin n → cvqcPrivate21_TargetPadPair v)
    (hKey : ∀ j, key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (select j))) :
    let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) key
    let next := (targetCCZCompletePadCut select split tracks π order b).reindex (old,targetCCZPhysicalFreshPads key)
    padComponents _ ∘ next.1 = LivePreparedRoster.replaceKeys select (padComponents _ ∘ old)
      (nativeUseBoundaryWorkingKeys split tracks π p b 10) := by
  intro p next
  have h := congrArg Prod.fst (targetCCZCompletePadCut_original select split tracks π order b key old)
  dsimp only at h
  rw [show next.1 = _ from h]
  have hData : ∀ j, p.1 (targetCCZIncomingPadSlots j) = old (select j) :=
    cvqcPrivate21_targetCCZOriginalUsePads_data select tracks _ key old hKey
  change (padComponents _ ∘ (targetCCZOriginalPadEquiv v select split tracks π b
    (old,(fun j => p.1 j.val),p.2)).1) = _
  rw [targetCCZOriginalPadEquiv_live v select split tracks π b old p hData]
  congr 1
  unfold nativeUseBoundaryWorkingKeys
  rw [nativeUseBoundaryKeys_last]
  funext j
  apply congrArg (fun r : Fin 6 => useKeyTrajectory split tracks π b.1 b.2.1 b.2.2 (originalNativeUseKeys p) (useWire r))
  apply Fin.ext
  change j.val = j.val % 6
  rw [Nat.mod_eq_of_lt (by have hj := j.isLt; omega)]

/-- At a fixed CCZ report and decoded branch, the actual clipped reports
pass exactly the ten shifted tests supplied by the complete key tape. -/
theorem targetCCZCompletePadCut_accept {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (old : Fin n → cvqcPrivate21_TargetPadPair v)
    (hKey : ∀ j, key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (select j)))
    (cap : ℕ) (width : Fin 10 → ℕ) (raw : ∀ s, Qubits (width s)) :
    let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) key
    let next := (targetCCZCompletePadCut select split tracks π order b).reindex (old,targetCCZPhysicalFreshPads key)
    decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p)
      (targetCCZNativeRawTape v cap width raw) = some b ↔
      ∀ s : Fin 10, let g := nativeUseLayerGroup s
        targetCCZGroupNativeSelector v g cap (raw s) + (next.2.1.1 s).1 ∈ nativeUseGroupAcceptSet v π b g := by
  intro p next
  have h := congrArg Prod.snd (targetCCZCompletePadCut_original select split tracks π order b key old)
  dsimp only at h
  rw [show next.2.1 = _ from h]
  exact targetCCZPadCut_accept select split tracks π b old p
    (cvqcPrivate21_targetCCZOriginalUsePads_data select tracks _ key old hKey) cap width raw

/-- Read the private keys from the original typed store and roster rows.
At each of the ten arbitrary-prover read cuts the corresponding tape
entry is the physical measured pad of the literal invocation. -/
theorem targetCCZCompletePadCut_measured {v n base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (select : Fin 3 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (keys : RegisterKeys v 6) (old : Fin n → cvqcPrivate21_TargetPadPair v)
    (hKey : ∀ j, keys (Fin.natAdd 3 j) = padComponents _ (old (select j))) (s : Fin 10) :
    let key := targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
    let p := targetCCZSelectedOriginalPads G fallback tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) keys
    let next := (targetCCZCompletePadCut select split tracks π order b).reindex (old,targetCCZPhysicalFreshPads key)
    let g := nativeUseLayerGroup s
    next.2.1.1 s = g.physicalWordPad v
      (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p) g) := by
  intro key p next g
  have h := congrArg Prod.snd (targetCCZCompletePadCut_original select split tracks π order b key old)
  dsimp only at h
  rw [show next.2.1 = _ from h]
  apply targetCCZPadCut_measured
  apply cvqcPrivate21_targetCCZOriginalUsePads_data
  intro j
  exact (targetCCZBankKey_initial G fallback keys (.inl (Fin.natAdd 3 j))).trans (hKey j)

end QSampVerif

end


