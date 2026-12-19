-- Prove2me | Definitions.hex_11.hex_d2.Def_CVQC_TargetCircuit_dfeff27f3d
-- name    : CVQC_TargetCircuit_dfeff27f3d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:11:45.324769+00:00
-- url     : https://prove2.me/theorems/11d2a750-451d-5c3f-9b23-a5a18e552ddf
-- title:
--   Target CCZ Decode From Layout
-- statement:
--   - **Target CCZ Decode From Layout.** A successful literal target CCZ callback has the full required clipped widths and a unique complete strict decode on its original incoming and fresh keys.
--   - **Target Hadamard Decode From Layout.** A successful literal H gate contains the full clipped Bell reply and its unique analytical label from the original fresh key.
--   - **Target Original Four Handoff.** The original Four replay already determines the concrete accepted target chart from its public placement and terminal key bytes.
--   - **Target Selected CCZ Layout Step.** The actual complete strict CCZ record on an original accepted layout uses the selected physical commands and installs the pad-tape successor on the original global live chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetCCZDecodeFromLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZDecodeFromLayout.lean), [Lem_QSampVerif_ProtocolTargetHadamardDecodeFromLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHadamardDecodeFromLayout.lean), [Lem_QSampVerif_ProtocolTargetOriginalFourHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalFourHandoff.lean), [Lem_QSampVerif_ProtocolTargetSelectedCCZLayoutStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedCCZLayoutStep.lean), [Lem_QSampVerif_ProtocolTargetSelectedHadamardStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedHadamardStep.lean), [Lem_QSampVerif_ProtocolTargetSelectedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedReplay.lean), [Lem_QSampVerif_ProtocolTargetInitialCipherProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetInitialCipherProduct.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestFold.lean), [Lem_QSampVerif_ProtocolTargetSelectedActualReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedActualReplay.lean), [Lem_QSampVerif_ProtocolTargetSelectedPathCommand](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedPathCommand.lean), [Lem_QSampVerif_ProtocolTargetSelectedTerminalGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedTerminalGuard.lean), [Lem_QSampVerif_ProtocolTargetSuccessfulGateRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSuccessfulGateRecords.lean), [Lem_QSampVerif_ProtocolTargetCCZAuxCipherProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZAuxCipherProduct.lean), [Lem_QSampVerif_ProtocolTargetInitialPadBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetInitialPadBank.lean), [Lem_QSampVerif_ProtocolTargetPhysicalReadBasis](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPhysicalReadBasis.lean), [Lem_QSampVerif_ProtocolTargetSelectedGuardActual](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSelectedGuardActual.lean), [Lem_QSampVerif_ProtocolTargetSuccessfulRefinement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetSuccessfulRefinement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZDecodeFromLayout.lean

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

import Definitions.hex_a5.hex_7e.Def_CVQC_TargetCircuit_2b92a64753
import Definitions.hex_ad.hex_67.Def_CVQC_TargetCircuit_5e4c13b5b8
import Definitions.hex_70.hex_91.Def_CVQC_TargetCircuit_ad354713d8
import Definitions.hex_a4.hex_28.Def_CVQC_TargetCircuit_84803dd432
import Definitions.hex_83.hex_80.Def_CVQC_TargetCircuit_6389f2bcea
import Definitions.hex_29.hex_b6.Def_CVQC_TargetCircuit_bec30cd157
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba
import Definitions.hex_d5.hex_e6.Def_CVQC_TargetCircuit_d7fde49581
import Definitions.hex_3c.hex_c5.Def_CVQC_TargetCircuit_c63114bac8
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
import Definitions.hex_bd.hex_6e.Def_CVQC_TargetCircuit_01288f33c6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZDecodeFromLayout


set_option autoImplicit false
set_option maxHeartbeats 4350000
set_option maxRecDepth 13500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate1_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- A successful literal target CCZ callback has the full required
clipped widths and a unique complete strict decode on its original
incoming and fresh keys. -/
theorem targetCCZDecode_onSuccessfulLayout
    {context bank roots offset prepare feedback bounds step : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hRoots : TargetCCZRootFromViewSpec roots)
    (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFeedback : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds step)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) (i : TargetCCZIndex lam C)
    (operand : Fin 3 ↪ Fin (cvqcPrivate1_Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz (operand 0) (operand 1) (operand 2)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let k := clock x+targetReadGateStart lam C i.val.val
    let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape)
    let reply (j : ℕ) := ((((tr[k+j]?).map Prod.snd).getD []).take (V.msgBound x))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
      (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial old : RegisterKeys v (cvqcPrivate1_Width lam C))
      (chart : LivePreparedRoster v depth (cvqcPrivate1_Width lam C) (targetInstructionRosterBase lam C i.val.val) (protocolPreparationJobs lam C)),
      let fresh := (B.selectedPadInput run hJobs hDepth state initial).ccz i
      let retained := encOpt (some state.verifierState.code)
      let live := chart.rows B.place old
      run.roster = B.roster →
      run.stateAt split tracks first (V.msgBound x) tr = some state →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation run.π)),tup run.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      k+10 ≤ tr.length → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val.val],tup live]))).isSome = true →
      (∀ j : Fin 10, (cczUseReadWord j).length*(3*7^v) ≤ (reply j).length) ∧
      ∃! d : UseDecodedRecord,
        let chosen := orderedNativeUseMembers (useDecodedBit d.2.2) order
        let key := targetCCZOriginalUsePads tracks chosen (targetCCZSelectedGateKeys operand old fresh)
        decodeNativeUse split tracks run.π (originalNativeUseAux key) (originalNativeUseKeys key)
          (useBankRawRecord (targetCCZClippedBankReports v (fun s => reply s))) = some d := by
  intro x μ v depth view k order reply B R hJobs hDepth state initial old chart fresh retained live
    hRoster hState hBank hOffset hBounds hTime hGates hReports hSuccess
  obtain ⟨rooted,hRows,_⟩ := targetRootedLiveChart i.val operand hGate B R hJobs hRoster chart old
  obtain ⟨A,incoming,G,fallback,keys,hIncoming,hData,_,hRequest,_,_,_,hMagicKey,hDataKey⟩ :=
    targetCCZRootedRequest_geometry hContext hRoots hPrepare V lam C tape first offsetBits split tracks i.val operand hGate
      R hJobs hDepth state rooted old hOffset
  let r := targetCCZRootOrdinal lam C i.val.val
  let hr := (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootIndex_at i)).choose
  let root := R.rootAt ⟨r,hr⟩
  let P := root.layout
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth root.before root.after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let liveR := rooted.rows global old
  have hLive (q : Fin 3) : (operand q).val < liveR.length := by
    simpa only [liveR,LivePreparedRoster.rows,targetLiveRecords_length] using (operand q).isLt
  have hData' (q : Fin 3) : incoming (E (.inr q)) = liveR[(operand q).val]'(hLive q) :=
    (hData q).trans (targetLiveRecords_at (rooted.place.trans global) old (operand q)).symm
  let hRequests := hRequest tape rfl
  dsimp only [TargetCCZFixedRequest] at hRequests
  have hAdvance := targetCCZAdvance_onTypedView split tracks hFeedback hStep A incoming G fallback R.π order keys hIncoming
    V lam C tape tr (clock x) gates reports i.val operand liveR hLive (context view) retained hGate hData' hTime
    (hRequests tr hState hBank) hBounds
  have hPad := B.selectedPadInput_ccz R hJobs hDepth state initial i
  have hBankKey := targetCCZBankKey_selectedGateKeys G fallback keys operand old fresh
    (fun q => (hMagicKey q).trans (hPad.1 q)) hDataKey (hPad.2 A)
  let seed := targetCCZInitialKeyState G.incomingPlace keys
  let select (d : UseDecodedRecord) := orderedNativeUseMembers (useDecodedBit d.2.2) order
  let raw := targetCCZClippedBankReports v (fun s => reply s)
  let original (member : Fin 3 → Bool) := targetCCZSelectedOriginalPads G fallback tracks member keys
  let opened (member : Fin 3 → Bool) := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand old fresh)
  have hKeys (member : Fin 3 → Bool) : original member = opened member := by
    change targetCCZOriginalUsePads tracks member (targetCCZBankKey G fallback seed) = _
    rw [hBankKey]
  let decode (member : Fin 3 → Bool) := decodeNativeUse split tracks R.π
    (originalNativeUseAux (original member)) (originalNativeUseKeys (original member)) (useBankRawRecord raw)
  let outcome := (List.range 10).foldl (fun o j => o.bind (targetCCZNativeAdvance G fallback split tracks R.π order j (reply j))) (some seed)
  have hSuccess' : outcome.isSome = true := by
    have hRows' : liveR = live := hRows
    change step (tup [tup [tup [context view,retained],unary i.val.val],tup liveR]) = encOpt (outcome.map _) at hAdvance
    rw [hRows'] at hAdvance
    have hOK := hSuccess
    rw [hAdvance,targetVerifierOption_encOpt,Option.isSome_map] at hOK
    exact hOK
  obtain ⟨final,hFinal⟩ := Option.isSome_iff_exists.mp hSuccess'
  let hWidth (s : Fin 10) := ((Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound s)).trans hReports)
  let hCircuit (s : Fin 10) := ((Nat.mul_le_mul_right (3*7^v) (cczUseReadGateWord_bound s)).trans hGates)
  obtain ⟨hFits,d,hDecoded,hMember⟩ := targetCCZReplay_nativeDecode_of_clipped G fallback split tracks R.π order keys reply
    hWidth final hFinal
  have hDecode : decode (select d) = some d := hDecoded
  refine ⟨hFits,d,?_,?_⟩
  · change decodeNativeUse split tracks R.π (originalNativeUseAux (opened (select d)))
      (originalNativeUseKeys (opened (select d))) (useBankRawRecord raw) = some d
    rw [← hKeys]
    exact hDecode
  · intro e hE
    change decodeNativeUse split tracks R.π (originalNativeUseAux (opened (select e)))
      (originalNativeUseKeys (opened (select e))) (useBankRawRecord raw) = some e at hE
    rw [← hKeys] at hE
    have hDecodeE : decode (select e) = some e := hE
    obtain ⟨states,hStates,hMemberE,_⟩ := targetCCZReplay_onClippedReports G fallback split tracks R.π order keys raw e
      hWidth hCircuit tr k (V.msgBound x) (fun s => targetCCZClippedBankReports_prefix v reports (fun s => reply s) s (hFits s) (hWidth s)) hDecodeE
    have hAt : outcome = some (states (Fin.last 10)) := hStates (Fin.last 10)
    have hFinal' : states (Fin.last 10) = final := Option.some.inj (hAt.symm.trans hFinal)
    have hSelect : select e = select d := by
      change (states (Fin.last 10)).verifierState.member 0 0 = select e at hMemberE
      rw [hFinal'] at hMemberE
      exact hMemberE.symm.trans hMember
    rw [hSelect,hDecode] at hDecodeE
    exact (Option.some.inj hDecodeE).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHadamardDecodeFromLayout


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate2_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- A successful literal H gate contains the full clipped Bell reply
and its unique analytical label from the original fresh key. -/
theorem targetHadamardDecode_onSuccessfulLayout
    {context bank step feedback : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context)
    (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    (hStep : ∀ ctx saved i live, step (tup [tup [tup [ctx,saved],unary i],live]) = feedback (tup [tup [ctx,unary i],live]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient : ℕ) (i : TargetHadamardIndex lam C) (q : Fin (cvqcPrivate2_Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .h q) (retained : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let k := clock x+targetReadGateStart lam C i.val.val
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial old : RegisterKeys v (cvqcPrivate2_Width lam C))
      (chart : LivePreparedRoster v depth (cvqcPrivate2_Width lam C) (targetInstructionRosterBase lam C i.val.val) (protocolPreparationJobs lam C)),
      let fresh := (B.selectedPadInput R hJobs hDepth state initial).hadamard i
      let live := chart.rows B.place old
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup B.roster] →
      ∀ (hRound : k < tr.length),
        let reply := (tr[k]'hRound).2.take (V.msgBound x)
        (targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val.val],tup live]))).isSome = true →
        2*(3*7^v) ≤ reply.length ∧
          (decodeBell v R.π (old q) (padComponents _ fresh.1)
            (nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0)).isSome = true := by
  intro x μ v depth view k B R hJobs hDepth state initial old chart fresh live hBank hRound reply hSuccess
  let data (j : Fin (3*7^v)) := B.place (chart.place (q,j))
  have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
  have hRow : live[q.val]'hLive = targetLivePacket data (old q) := targetLiveRecords_at _ _ _
  obtain ⟨L,hLeaf,hFit,hWidths,hRoster,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
    lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i.val q hGate
  have hCtx := hContext V lam C tape tr _ _ hBank
  have hActual := hFeedback V lam C tape i.val q L B.keys B.roster live depth hLeaf data R.π (old q) tr (clock x) hLive hRound
    hGate hRow hFit hWidths B.keyDigits hRoster
  rw [hStep,hCtx,hActual] at hSuccess
  let firstKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩
  let secondKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (L.distillationBank B.keys) 0 depth ⟨1,by decide⟩
  let decoded := decodeBell v R.π (old q) firstKey (nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0)
  let output (label : BellLabel) := targetLivePacket (preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩)
    (absorbLogicalFrame R.π secondKey label.1 label.2)
  change (targetVerifierOption (if 2*(3*7^v) ≤ reply.length then encOpt (decoded.map fun p => tup (live.set q.val (output p)))
    else [false])).isSome = true at hSuccess
  split at hSuccess
  · rename_i hFitReply
    rw [targetVerifierOption_encOpt,Option.isSome_map] at hSuccess
    have hFresh : padComponents _ fresh.1 = firstKey :=
      (B.selectedPadInput_hadamard R hJobs hDepth state initial i L hRoster).1
    rw [hFresh]
    exact ⟨hFitReply,hSuccess⟩
  · contradiction

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourHandoff


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ NativeEvalProgram HNTest HNTest.NativeMeasurement NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

/-- The original Four replay already determines the concrete accepted
target chart from its public placement and terminal key bytes. -/
def HNTest.NativeMeasurement.FourRosterReplay.targetAcceptedLayout
    {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys) :
    TargetAcceptedLayout v depth ambient lam C :=
  ⟨bits,base,sourceRounds,π,tapes,keys,F.rows,F.fits,F.keyCount,F.keyWidth⟩

theorem TargetAcceptedLayout.eq_of_matchesFourData
    {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (h : B.MatchesFourData bits base sourceRounds π tapes keys) :
    B = F.targetAcceptedLayout := by
  cases B
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

/-- A later accepted target history reads the same original terminal
key words as the disclosure boundary of that history. -/
theorem TargetAcceptedLayout.matchesFourData_prefix
    {v depth ambient lam bits base sourceRounds : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes : List Str}
    (B : TargetAcceptedLayout v depth ambient lam C) (S : QFHEScheme) (V : ClassicalVerifier)
    (boundary : ℕ) (tape : Str) (preparation full : Transcript) (p : RSPPublicSetup)
    (hPrefix : preparation <+: full)
    (h : B.MatchesFourData bits base sourceRounds π tapes (protocolCCZRecordedKeys S V lam C boundary tape full p)) :
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let first := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 first plans
    first+mbqcPlanEdgeRounds plans+(copies.map MBQCVerifierCopy.terminalRounds).sum ≤ preparation.length →
    B.MatchesFourData bits base sourceRounds π tapes (protocolCCZRecordedKeys S V lam C boundary tape preparation p) := by
  intro plans first copies hFit
  have hKeys := protocolCCZRecordedKeys_take S V lam C boundary tape full p preparation.length hFit
  rw [← List.prefix_iff_eq_take.mp hPrefix] at hKeys
  exact hKeys.symm ▸ h

/-- Reopen the accepted target layout on the concrete preparation
prefix and its unchanged later private tape. This identifies the exact
serialized key bank consumed by the original Four replay. -/
theorem TargetAcceptedLayout.matchesFourData_disclosure
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit)
    (tape referenceTape : Str) (preparation full : Transcript) {ambient : ℕ} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let referencePlans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let ref := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length referencePlans
    ∀ B : TargetAcceptedLayout v depth ambient lam C,
      preparation <+: full → front.rounds x ≤ preparation.length → plans = referencePlans →
      B.MatchesFourData (protocolCoinPrecision μ) (physicalBase x).length
        (2*rspAttemptCount p.calibration p.modes.length p.defect+1)
        (protocolPrivatePermutation lam C boundary tape) (protocolPreparationRunTapes lam C boundary tape)
        (protocolCCZRecordedKeys S V lam C boundary tape full p) →
      B.MatchesFourData (protocolCoinPrecision μ) (physicalBase x).length
        (2*rspAttemptCount ref.calibration ref.modes.length ref.defect+1)
        (protocolPrivatePermutation lam C boundary tape) (protocolPreparationRunTapes lam C boundary tape)
        (protocolCCZRecordedKeys S V lam C boundary tape preparation ref) := by
  intro x μ v depth boundary plans referencePlans p ref B hPrefix hLen hPlans hFull
  obtain ⟨_,_,_,_,_,_,hClock,_,_,_⟩ := hFront lam C tape
  let first := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
  have hFit : first+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 first plans).map MBQCVerifierCopy.terminalRounds).sum ≤ preparation.length := by
    rw [mbqcVerifierCopies_terminalRounds,protocolRosterPlansFromTape_geometry lam C boundary tape]
    exact hClock ▸ hLen
  have hPrefixData := B.matchesFourData_prefix S V boundary tape preparation full p hPrefix hFull hFit
  have hRef : p = ref := congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
  exact hRef ▸ hPrefixData

/-- The original strict Four and decoration output is already the
selected forest product on the accepted target chart. Every other
physical coordinate retains its actual measured amplitude. -/
theorem targetOriginalFour_decorated_output
    {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (h : B.MatchesFourData bits base sourceRounds π tapes keys)
    (raw : F.StrictReportArray) (hg : 2*(3*7^v) ≤ gates)
    (ref : ({i : Fin ambient // i ∉ Set.range F.originalWirePlacement} → Bool) → ℂ) :
    let ψ := fourForestState F.originalWirePlacement F.originalColumns ref
    let afterFour := (List.ofFn fun i => F.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
    let decorated := (List.ofFn fun i => F.gadgetSharedRecord i hg).foldl sharedEvalCoreStep afterFour
    let actual := B.fourReplay gates reports F.slots
    ∃ residual : QState ambient, SupportedAwayFrom (forestSelectedWires B.place FourRosterReplay.isPreparedLeaf) residual ∧
      ∀ x, decorated x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf actual.preparedLeaf x * residual x := by
  have hEq := B.eq_of_matchesFourData F h
  subst B
  exact F.strict_decorated_selected raw hg ref

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedCCZLayoutStep


set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 15500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate4_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate4_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The actual complete strict CCZ record on an original accepted
layout uses the selected physical commands and installs the pad-tape
successor on the original global live chart. -/
theorem targetCCZSelectedStep_onLayout
    {context sendContext bank roots offset prepare feedback bounds step command send : Str → Str} {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFeedback : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds step)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) (i : TargetCCZIndex lam C) (a d e : Fin (cvqcPrivate4_Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz a d e) (b : TargetPadRefinement lam C)
    (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let j := targetReadGateStart lam C i.val.val
    let k := clock x+j
    let op : Fin 3 → Fin (cvqcPrivate4_Width lam C) := ![a,d,e]
    let operand := targetCCZOperandEmbedding lam C i.val op hGate
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (chart : LivePreparedRoster v depth (cvqcPrivate4_Width lam C) (targetInstructionRosterBase lam C i.val.val) (protocolPreparationJobs lam C))
      (s : TargetGatePadState R.π split tracks b i.val.val),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let r := targetCCZRootOrdinal lam C i.val.val
      let hr := (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootIndex_at i)).choose
      let root := R.rootAt ⟨r,hr⟩
      let P := root.layout
      let node := r*cczDistillationNodes depth
      let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
        (targetCompiledGatePadCut_ccz R.π split tracks b i.val op hGate)) (s.openFuture i.val).1
      let retained := encOpt (some state.verifierState.code)
      let live := chart.rows B.place (padComponents _ ∘ s.live)
      let reply (s : ℕ) := ((((tr[k+s]?).map Prod.snd).getD []).take (V.msgBound x))
      R.roster = B.roster →
      (∀ past ∈ tr :: List.ofFn (fun u : Fin 10 => tr.take (k+u.val)),
        R.stateAt split tracks first (V.msgBound x) past = some state ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      k+10 ≤ tr.length → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ s : Fin 10, reply s = (List.ofFn (raw (j+s.val))).take (V.msgBound x)) →
      (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (reply s).length) →
      (∀ q, state.live (targetCCZRootPlacement P hDepth node state) (targetCCZRootOrigin P hDepth node state root.keyDigits) q =
        padComponents _ (fresh.1 q)) →
      (∀ (A : TargetCCZAuxiliaryBank v root.before.length depth P.roster) (q : TargetCCZAuxPacket),
        let origin := A.keyOrigin q
        nativePreparedPacketKeys origin.kind v origin.bank origin.first origin.height origin.row = padComponents _ (fresh.2 q)) →
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = b.order i.val →
      (∀ g, targetRefinedCCZMember b i.val g = selected (i,g)) →
      (∀ q w, B.place (chart.place (q,w)) = input.liveAt selected i.val.val (q,w)) →
      targetCompiledLiteralGateCheck R.π split tracks (V.msgBound x) b native raw i.val.val s.live (s.openFuture i.val).1 →
      (∀ u : Fin 10, let past := V.view x tape (tr.take (k+u.val))
        send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,tup live]),retained]) =
          input.command split tracks selected gates reports (j+u.val)) ∧
      ∃ next : LivePreparedRoster v depth (cvqcPrivate4_Width lam C) (targetInstructionRosterBase lam C (i.val.val+1)) (protocolPreparationJobs lam C),
        step (tup [tup [tup [context view,retained],unary i.val.val],tup live]) =
          encOpt (some (tup (next.rows B.place (padComponents _ ∘ (s.advance i.val).live)))) ∧
        ∀ q w, B.place (next.place (q,w)) = input.liveAt selected (i.val.val+1) (q,w) := by
  intro x μ v depth view j k op operand B R hJobs hDepth state chart s input r hr root P node fresh retained live reply
    hRoster hAt hOffset hBounds hTime hGates hReports hRaw hWidth hMagicPads hAuxPads hOrder hMember hChart hCheck
  let hOperand : (compiledTargetWord lam C)[i.val] = .ccz (operand 0) (operand 1) (operand 2) := hGate
  let old := padComponents (Positions v) ∘ s.live
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth root.before root.after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
  let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape)
  change order = b.order i.val at hOrder
  obtain ⟨rooted,hRows,hPlace⟩ := targetRootedLiveChart i.val operand hOperand B R hJobs hRoster chart old
  obtain ⟨A,incoming,G,fallback,keys,hIncoming,hData,hFreshPlace,hRequest,_,hMagic,hDataPlace,hMagicKey,hDataKey⟩ :=
    targetCCZRootedRequest_geometry hSendContext hRoots hPrepare V lam C tape first offsetBits split tracks i.val operand hOperand
      R hJobs hDepth state rooted old hOffset
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have hBankKey := targetCCZBankKey_selectedGateKeys G fallback keys operand old fresh
    (fun q => (hMagicKey q).trans (hMagicPads q)) (fun q => hDataKey q) (hAuxPads A)
  have hBefore : root.before.length = targetInstructionRosterBase lam C i.val.val := by
    have h := hJobs.symm ▸ targetCCZRootIndex_at i
    change (cczRootJobIndices R.jobs)[r]? = _ at h
    rw [List.getElem?_eq_getElem hr,Option.some.injEq] at h
    exact root.prefixLength.trans h
  have hCut : root.before.length+cczEvaluationJobs.length ≤ targetInstructionRosterBase lam C (i.val.val+1) := by
    rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag,gatePreparationJobs,List.length_append,← hBefore]
    exact Nat.add_le_add_left (Nat.le_add_right ..) _
  let liveR := rooted.rows global old
  have hLiveCount (q : Fin 3) : (operand q).val < liveR.length := by
    simpa only [liveR,LivePreparedRoster.rows,targetLiveRecords_length] using (operand q).isLt
  have hData' (q : Fin 3) : incoming (E (.inr q)) = liveR[(operand q).val]'(hLiveCount q) :=
    (hData q).trans (targetLiveRecords_at (rooted.place.trans global) old (operand q)).symm
  have hRooted (q w) : global (rooted.place (q,w)) = input.liveAt selected i.val.val (q,w) :=
    (congrArg (fun e : _ ↪ Fin ambient => e (q,w)) hPlace).trans (hChart q w)
  have hGeom := B.selectedPhysicalInput_ccz R hJobs hDepth state i
  have hRoot : input.root i = targetCCZRootPlacement P hDepth node state := by
    exact hGeom.1
  have hAux : input.auxiliary i = P.targetUseFreshPlacement := by exact hGeom.2
  have hBank : input.bank i operand (input.liveAt selected i.val.val) = G.place :=
    input.bank_eq_geometry i operand _ G (fun q w => (hMagic q w).trans (congrFun hRoot (q,w)).symm)
      (fun q w => (hDataPlace q w).trans (hRooted (operand q) w))
      (fun q w => (hFreshPlace q w).trans (congrFun hAux (q,w)).symm)
  obtain ⟨hDecode,hNextPads⟩ := targetGatePadState_ccz R.π split tracks (V.msgBound x) b native raw i.val a d e hGate s hCheck
  let d₀ := b.ccz i.val
  let key := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit d₀.2.2) order)
    (targetCCZSelectedGateKeys operand old fresh)
  have hDecode' : decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
      (useBankRawRecord (targetCCZClippedBankReports v (fun s => reply s))) = some d₀ := by
    have he : (fun s : Fin 10 => reply s) = fun s => (List.ofFn (raw (j+s.val))).take (V.msgBound x) := funext hRaw
    rw [he,targetCCZClippedBankReports_decode]
    change decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
      (targetCCZNativeRawTape v (V.msgBound x) (fun s => (native (j+s.val)).outW.length) (fun s => raw (j+s.val))) = _
    dsimp only [key]
    rw [hOrder]
    exact hDecode
  have hChosen (q : Fin 3) : orderedNativeUseMembers (useDecodedBit d₀.2.2) order q = selected (i,q) := by
    rw [hOrder]
    exact hMember q
  have hRequests := hRequest tape rfl
  dsimp only [TargetCCZFixedRequest] at hRequests
  obtain ⟨hCommands,next,hAdvance,hNext⟩ := targetCCZSelectedStep_onRootedChart split tracks hFeedback hStep hCommand hSend
    P rooted A incoming G fallback R.π order keys hIncoming hFreshPlace V tape tr (clock x) gates reports i operand hOperand
    s.live fresh hBankKey d₀ input selected retained hCut hTime hData' (by
      intro view hSeen
      rcases List.mem_cons.mp hSeen with rfl | hSeen
      · have h := hAt tr (List.mem_cons_self ..)
        exact hRequests tr h.1 h.2
      · obtain ⟨u,he⟩ := List.mem_ofFn.mp hSeen
        subst view
        have h := hAt (tr.take (k+u.val)) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨u,rfl⟩))
        exact hRequests _ h.1 h.2) hBounds hGates hReports hWidth hDecode' hChosen hBank hRooted
  constructor
  · intro u past
    have h := hCommands u
    change send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,tup liveR]),retained]) =
      input.command split tracks selected gates reports (j+u.val) at h
    rw [show liveR = live from hRows] at h
    exact h
  · obtain ⟨nextGlobal,hNextPlace,hNextRows⟩ := targetRootedChart_toLayout i.val operand hOperand B R hJobs hRoster _ next
    have hContextFull : sendContext view = context view := by
      have h := (hAt tr (List.mem_cons_self ..)).2
      exact (hSendContext V lam C tape tr _ _ h).trans (hContext V lam C tape tr _ _ h).symm
    change step (tup [tup [tup [sendContext view,retained],unary i.val.val],tup liveR]) =
      encOpt (some (tup (next.rows global (padComponents _ ∘ ((targetCCZCompletePadCut operand split tracks R.π order d₀).reindex
        (s.live,fresh)).1)))) at hAdvance
    have hRows' : liveR = live := hRows
    have hNextRows' (keys : RegisterKeys v (cvqcPrivate4_Width lam C)) : next.rows global keys = nextGlobal.rows B.place keys :=
      (hNextRows keys).symm
    change (s.advance i.val).live = ((targetCCZCompletePadCut operand split tracks R.π (b.order i.val) d₀).reindex (s.live,fresh)).1 at hNextPads
    rw [hContextFull,hRows',hNextRows',hOrder,← hNextPads] at hAdvance
    refine ⟨nextGlobal,hAdvance,?_⟩
    intro q w
    exact (congrArg (fun e : _ ↪ Fin ambient => e (q,w)) hNextPlace).trans (hNext q w)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedHadamardStep


set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical
attribute [local irreducible] protocolScale

/-- A passing Hadamard row of the original strict tape advances the
actual live table with precisely the tape successor keys on the common
physical chart, even on an arbitrary clipped native transcript. -/
theorem targetHadamardStep_fromSelectedTape {context bank feedback step : Str → Str} {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    (hStep : ∀ ctx retained i live, step (tup [tup [tup [ctx,retained],unary i],live]) = feedback (tup [tup [ctx,unary i],live]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (ambient : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (b : TargetPadRefinement lam C)
    (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length) (retained : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let start := clock x
    let j := targetReadGateStart lam C i.val
    let view := V.view x tape tr
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (s : TargetGatePadState R.π split tracks b i.val),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      let fresh : (Report v × Report v) × (Report v × Report v) := cast (congrArg TargetGatePadCut.Fresh
        (targetCompiledGatePadCut_hadamard R.π split tracks b i q hGate)) (s.openFuture i).1
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup B.roster] →
      B.perm = flatTrapPermutation R.π →
      (∀ r w, B.place (chart.place (r,w)) = input.liveAt selected i.val (r,w)) →
      ∀ (hRound : start+j < tr.length),
      let reply := (tr[start+j]'hRound).2.take (V.msgBound x)
      reply = (List.ofFn (raw j)).take (V.msgBound x) → 2*(3*7^v) ≤ reply.length →
      (∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
        B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
        padComponents _ fresh.1 = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
          (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩ ∧
        padComponents _ fresh.2 = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
          (L.distillationBank B.keys) 0 depth ⟨1,by decide⟩) →
      targetCompiledLiteralGateCheck R.π split tracks (V.msgBound x) b native raw i.val s.live (s.openFuture i).1 →
      ∃ next : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C),
        step (tup [tup [tup [context view,retained],unary i.val],tup (chart.rows B.place (padComponents _ ∘ s.live))]) =
          encOpt (some (tup (next.rows B.place (padComponents _ ∘ (s.advance i).live)))) ∧
        ∀ r w, B.place (next.place (r,w)) = input.liveAt selected (i.val+1) (r,w) := by
  intro x μ v depth logical start j view B R hJobs hDepth state chart s input plans fresh hBank hPerm hChart hRound reply
    hRaw hWidth hFresh hCheck
  let old := padComponents (Positions v) ∘ s.live
  let live := chart.rows B.place old
  let data (w : Fin (3*7^v)) := B.place (chart.place (q,w))
  have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
  have hAt : live[q.val] = targetLivePacket data (old q) := targetLiveRecords_at _ _ _
  obtain ⟨L,hLeaf,hFit,hWidths,hRoster,hWires⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
    lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
  obtain ⟨hFirst,hSecond⟩ := hFresh L hRoster
  obtain ⟨hDecode,hKeys⟩ := targetGatePadState_hadamard R.π split tracks (V.msgBound x) b native raw i q hGate s hCheck
  have hCtx := hContext V lam C tape tr _ _ hBank
  have hDecode' : decodeBell v R.π (old q) (distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
      (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) (nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0) =
      some (b.hadamard i) := by
    rw [← hFirst,hRaw]
    exact hDecode
  have hActual := targetHadamardAdvance_clipped_onDecoded hStep hFeedback i q hGate L B.keys B.roster live hLeaf hFit hWidths
    B.keyDigits hRoster data (old q) hLive hAt V tape tr start R.π retained hRound (b.hadamard i) hCtx hWidth hDecode'
  let key := absorbLogicalFrame R.π (padComponents _ fresh.2) (b.hadamard i).1 (b.hadamard i).2
  have hNew (w : Fin (3*7^v)) : B.place (targetHadamardResourceAddress v depth lam C i q hGate (1,w)) =
      input.hadamard ⟨i,by rw [hGate]; rfl⟩ (1,w) :=
    (congrFun (B.selectedPhysicalInput_hadamard R hJobs hDepth state i q hGate) (1,w)).symm
  obtain ⟨next,hRows,hPhysical⟩ := targetSelectedLiveChart_hadamard input selected i q hGate chart B.place old key hChart hNew
  have hWire : preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩ =
      fun w => B.place (targetHadamardResourceAddress v depth lam C i q hGate (1,w)) := funext (hWires ⟨1,by decide⟩)
  rw [← hSecond,hWire,hRows] at hActual
  rw [hKeys]
  exact ⟨next,hActual,hPhysical⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedReplay


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript

private abbrev cvqcPrivate6_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate6_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- One original live replay boundary fixes both its physical packet
coordinates and its keys from the same absolute private pad tape. -/
def TargetSelectedReplayBoundary {v depth ambient lam : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C} {i : ℕ}
    (pads : TargetGatePadState π split tracks b i) (table : Option Str) : Prop :=
  ∃ chart : LivePreparedRoster v depth (cvqcPrivate6_Width lam C) (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C),
    table = some (tup (chart.rows global (padComponents _ ∘ pads.live))) ∧
      ∀ q w, global (chart.place (q,w)) = input.liveAt selected i (q,w)

/-- Original compiled replay with an exact authenticated row at every
boundary, obtained by advancing just the literal gate callbacks. -/
theorem targetSelectedReplay_onStrictTape {v depth ambient lam : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (p : OriginalTargetPadTape π split tracks b) (ctx seed : Str)
    (advance : Bool → Str → Str → Option Str)
    (hSeed : TargetSelectedReplayBoundary input selected global (targetGatePadStateAt π split tracks b p 0 (Nat.zero_le _)) (some seed))
    (hStep : ∀ (i : Fin (cvqcPrivate6_Last lam C)) (table : Str),
      let pad := targetGatePadStateAt π split tracks b p i.val i.isLt.le
      TargetSelectedReplayBoundary input selected global pad (some table) →
      TargetSelectedReplayBoundary input selected global (pad.advance i)
        (advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) table)) :
    ∀ k (hk : k ≤ cvqcPrivate6_Last lam C),
      TargetSelectedReplayBoundary input selected global (targetGatePadStateAt π split tracks b p k hk)
        (((targetLiveCompiledInstructions lam C (cvqcPrivate6_Last lam C) ctx).take k).foldl (targetLiveAdvance advance) (some seed)) := by
  intro k
  induction k with
  | zero => intro _; exact hSeed
  | succ k ih =>
    intro hk
    let i : Fin (cvqcPrivate6_Last lam C) := ⟨k,hk⟩
    let live := targetLiveCompiledInstructions lam C (cvqcPrivate6_Last lam C) ctx
    let replay n := (live.take n).foldl (targetLiveAdvance advance) (some seed)
    let pad := targetGatePadStateAt π split tracks b p k i.isLt.le
    obtain ⟨chart,hTable,hPlace⟩ := ih i.isLt.le
    let table := tup (chart.rows global (padComponents _ ∘ pad.live))
    have hBefore : replay i.val = some table := hTable
    obtain ⟨next,hNext,hPhysical⟩ := hStep i table ⟨chart,rfl,hPlace⟩
    let after := tup (next.rows global (padComponents _ ∘ (pad.advance i).live))
    have hAdvance : advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) table = some after := hNext
    have hReplay : replay (i.val+1) = some after :=
      targetLiveCompiledTrajectory_step_accepts lam C ctx seed (cvqcPrivate6_Last lam C) i i.isLt table after hBefore hAdvance
    exact ⟨next,hReplay,hPhysical⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetInitialCipherProduct


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate7_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate7_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

theorem targetTensorPad_mulVec_product {A B : Type*} [Fintype A] [Fintype B]
    (L : Matrix A A ℂ) (R : Matrix B B ℂ) (u : A → ℂ) (v : B → ℂ) (a : A) (b : B) :
    ((L ⊗ₖ R) *ᵥ (fun x : A × B => u x.1 * v x.2)) (a,b) = (L *ᵥ u) a * (R *ᵥ v) b := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ac_rfl

/-- Preparing the independently keyed original unopened resources is
the pointwise product of their physical ciphertext columns in the
chronological whole-gate basis. -/
theorem targetGateFuturePad_clear_succ {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (order : ℕ → Fin 3 → Bool) (i h : ℕ)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i (h+1))
    (x : targetGateFutureBasis v lam C i (h+1)) :
    (targetGateFuturePad π split tracks b i (h+1) p *ᵥ targetClearGateFuture v lam C order i (h+1)) x =
      (targetGateFreshPad π split tracks b i p.1 *ᵥ targetClearGateFresh v lam C order i) x.1 *
      (targetGateFuturePad π split tracks b (i+1) h p.2 *ᵥ targetClearGateFuture v lam C order (i+1) h) x.2 := by
  exact targetTensorPad_mulVec_product _ _ _ _ x.1 x.2

/-- Before the first literal target read, the chronological pad acts on
the original initialized live packets, on the actual unopened key
tape, and on the same carried reference factor. -/
theorem targetChronologicalInitialPad_clearProduct {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (T : Matrix R R ℂ) (order : ℕ → Fin 3 → Bool) (ξ : R → ℂ) :
    let n := cvqcPrivate7_Last lam C
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let χ : B 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore ξ) ∘ E
    ∀ x : B 0,
      (targetChronologicalPad hOut π split tracks b T p 0 *ᵥ χ) x =
        (∏ q : Fin (cvqcPrivate7_Width lam C), cipherBasis v π (padComponents _ (p.1 q)) false ((E x).1 q)) *
        ((targetGateFuturePad π split tracks b 0 n p.2 *ᵥ targetClearGateFuture v lam C order 0 n) (E x).2.1 *
          (T *ᵥ ξ) (E x).2.2) := by
  intro n B E χ x
  have hB : targetChronologicalPad hOut π split tracks b T p 0 =
      (targetGateBoundaryPad π split tracks b 0 T p.1 p.2 ()).submatrix E E :=
    targetChronologicalPad_gateAt hOut π split tracks b T p 0 (Nat.zero_le n) 0 rfl
  have hClear : χ ∘ E.symm = targetClearGateState v lam C order 0 ξ := by
    funext y
    change targetClearLoadedGate order 0 (targetClearInitialCore ξ) (E (E.symm y)) = _
    rw [E.apply_symm_apply]
    exact congrFun (targetClearInitialCore_loaded (v := v) (lam := lam) (C := C) (R := R) order ξ) y
  let live (a : RegisterBasis v (cvqcPrivate7_Width lam C)) :=
    encodeRegister v (cvqcPrivate7_Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun y (_ : Unit) => targetLogicalStateAt lam C 0 y) a ()
  let keys := padComponents (Positions v) ∘ p.1
  let fresh := targetGateFuturePad π split tracks b 0 n p.2
  let resource := targetClearGateFuture v lam C order 0 n
  have hLive (a : RegisterBasis v (cvqcPrivate7_Width lam C)) :
      (packetBankPadMatrix π keys *ᵥ live) a = ∏ q : Fin (cvqcPrivate7_Width lam C), cipherBasis v π (keys q) false (a q) := by
    rw [packetBankPadMatrix_mulVec]
    change applyRegisterPads π keys (fun x (_ : Unit) => live x) a () = _
    have hState : (fun x (_ : Unit) => live x) =
        fun x (_ : Unit) => encodeRegister v (cvqcPrivate7_Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (fun y (_ : Unit) => targetLogicalStateAt lam C 0 y) x () := rfl
    rw [hState,applyRegisterPads_encodeRegister]
    simp only [targetLogicalStateAt_zero]
    exact targetInitialEncoded_product π keys a
  have hTransport := congrFun (Matrix.submatrix_mulVec_equiv
    (targetGateBoundaryPad π split tracks b 0 T p.1 p.2 ()) χ E E) x
  rw [hB]
  refine hTransport.trans ?_
  change (targetGateBoundaryPad π split tracks b 0 T p.1 p.2 () *ᵥ (χ ∘ E.symm)) (E x) = _
  rw [hClear]
  change ((packetBankPadMatrix π keys ⊗ₖ (fresh ⊗ₖ T)) *ᵥ
    (fun a : TargetGateBoundaryBasis v lam C R 0 => live a.1 * (resource a.2.1 * ξ a.2.2))) (E x) = _
  have hProduct := targetTensorPad_mulVec_product (packetBankPadMatrix π keys) (fresh ⊗ₖ T) live
    (fun a => resource a.1 * ξ a.2) (E x).1 (E x).2
  change _ = (packetBankPadMatrix π keys *ᵥ live) (E x).1 *
    (((fresh ⊗ₖ T) *ᵥ (fun a => resource a.1 * ξ a.2)) (E x).2) at hProduct
  refine hProduct.trans ?_
  exact congrArg₂ (· * ·) (hLive (E x).1)
    (targetTensorPad_mulVec_product fresh T resource ξ (E x).2.1 (E x).2.2)

/-- The original pair of H packet pads encrypts precisely the prepared
Hadamard resource column in its two chronological endpoint slots. -/
theorem targetHadamardFreshPad_originalColumn {v : ℕ} (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (x : BellRecord v) :
    (packetPairPadMatrix v π p q *ᵥ
      (fun a : BellRecord v => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2)) x =
      encryptedHadamardResource v π p q x.1 x.2 := by
  unfold packetPairPadMatrix
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [encryptedHadamardResource,encryptPair,rawZIndex,zero_dotProduct,PauliBinary.sign_zero,add_zero,
    Equiv.coe_refl,Function.comp_id,one_mul]
  rfl

/-- The original verified Section 10 magic triple is the first
factor of the independently keyed fresh CCZ state. -/
theorem targetCCZGateFreshPad_clear_product {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : TargetCCZPhysicalFreshPads v) (order : Fin 3 → Bool) (x : TargetCCZGateFreshBasis v) :
    (targetCCZGateFreshPad π p *ᵥ targetClearCCZFresh order) x =
      authenticatedMagicColumn π (padComponents _ ∘ p.1) x.1 *
      (packetBankPadMatrix π (padComponents _ ∘ p.2) *ᵥ targetClearCCZAux order) x.2 := by
  have h := targetTensorPad_mulVec_product (packetBankPadMatrix π (padComponents _ ∘ p.1))
    (packetBankPadMatrix π (padComponents _ ∘ p.2))
    (authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)) (targetClearCCZAux order) x.1 x.2
  change _ = _ at h
  refine h.trans ?_
  apply congrArg (· * (packetBankPadMatrix π (padComponents _ ∘ p.2) *ᵥ targetClearCCZAux order) x.2)
  rw [packetBankPadMatrix_mulVec]
  change applyRegisterPads π (padComponents _ ∘ p.1)
      (fun a (_ : Unit) => encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
        (fun y (_ : Unit) => (CCZInjection.magicState (y 0,y 1,y 2) : ℂ)) a ()) x.1 () = _
  rw [applyRegisterPads_encodeRegister]
  rfl

private theorem cvqcPrivate7_targetClearGateFresh_eq_of_cczOrders (v lam : ℕ) (C : TargetCircuit)
    (left right : ℕ → Fin 3 → Bool)
    (h : ∀ i : TargetCCZIndex lam C, left i.val.val = right i.val.val) (i : ℕ) :
    targetClearGateFresh v lam C left i = targetClearGateFresh v lam C right i := by
  change @Eq (targetGateFreshBasisAt v (compiledTargetWord lam C)[i]? → ℂ)
    (targetClearGateFreshAt v (left i) (compiledTargetWord lam C)[i]?)
    (targetClearGateFreshAt v (right i) (compiledTargetWord lam C)[i]?)
  generalize hGate : (compiledTargetWord lam C)[i]? = g
  cases g with
  | none => rfl
  | some g =>
    cases g with
    | h q => rfl
    | ccz a b c =>
      obtain ⟨hi,hAt⟩ := List.getElem?_eq_some_iff.mp hGate
      let k : Fin (cvqcPrivate7_Last lam C) := ⟨i,hi⟩
      have hGate' : (compiledTargetWord lam C)[k] = .ccz a b c := hAt
      have hTag : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[k] = false := by
        simp [hGate',PhysicalEmitter.gateTag]
      have hOrder : left i = right i := h ⟨k,hTag⟩
      rw [hOrder]

private theorem cvqcPrivate7_targetClearGateFuture_eq_of_cczOrders (v lam : ℕ) (C : TargetCircuit)
    (left right : ℕ → Fin 3 → Bool)
    (h : ∀ i : TargetCCZIndex lam C, left i.val.val = right i.val.val) (i n : ℕ) :
    targetClearGateFuture v lam C left i n = targetClearGateFuture v lam C right i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [targetClearGateFuture,cvqcPrivate7_targetClearGateFresh_eq_of_cczOrders v lam C left right h i,ih (i+1)]

/-- The loaded target ket at the first original read, before applying
the common ciphertext operator. -/
noncomputable def TargetPhysicalPadInput.initialCipherColumn {v lam : ℕ} {C : TargetCircuit}
    {R : Type} [Fintype R] (input : TargetPhysicalPadInput v lam C)
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (T : Matrix R R ℂ) (ξ : R → ℂ) :
    targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ :=
  let e := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
  let order (j : ℕ) := if h : j < cvqcPrivate7_Last lam C then b.order ⟨j,h⟩ else fun _ => false
  targetChronologicalPad hOut π split tracks b T (input.tape π split tracks b) 0 *ᵥ
    (targetClearLoadedGate order 0 (targetClearInitialCore ξ) ∘ e)

/-- The exact padded initial target column depends on the physically
indexed keys and the original CCZ order. Later strict readouts produce
the same column for every refinement of those original inputs. -/
theorem TargetPhysicalPadInput.initialColumn_eq_of_cczOrders {v lam : ℕ} {C : TargetCircuit}
    {R : Type} [Fintype R] (input : TargetPhysicalPadInput v lam C)
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : TargetPadRefinement lam C)
    (hOrders : ∀ i : TargetCCZIndex lam C, left.order i.val = right.order i.val)
    (T : Matrix R R ℂ) (ξ : R → ℂ) :
    input.initialCipherColumn hOut π split tracks left T ξ =
      input.initialCipherColumn hOut π split tracks right T ξ := by
  let E := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
  let orders (b : TargetPadRefinement lam C) (j : ℕ) := if h : j < cvqcPrivate7_Last lam C then b.order ⟨j,h⟩ else fun _ => false
  have hOrders' (i : TargetCCZIndex lam C) : orders left i.val.val = orders right i.val.val := by
    simp only [orders,dif_pos i.val.isLt]
    exact hOrders i
  have hClear : targetClearLoadedGate (v := v) (lam := lam) (C := C) (orders left) 0 (targetClearInitialCore ξ) =
      targetClearLoadedGate (v := v) (lam := lam) (C := C) (orders right) 0 (targetClearInitialCore ξ) := by
    rw [targetClearInitialCore_loaded,targetClearInitialCore_loaded]
    funext x
    simp only [targetClearGateState,cvqcPrivate7_targetClearGateFuture_eq_of_cczOrders v lam C (orders left) (orders right) hOrders']
  have hPad := targetChronologicalPad_initial_refinementEquiv hOut π split tracks left right T (input.tape π split tracks left)
  rw [input.tape_refinement π π split tracks left right] at hPad
  exact congrArg₂ (fun M f => M *ᵥ (f ∘ E)) hPad hClear

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestFold


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical BigOperators
attribute [local irreducible] protocolScale

noncomputable section

/-- The physical original selected wires for a single chronological
CCZ block, including its original temporary resource jobs. -/
def targetOriginalCCZBlockWires {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (i : TargetCCZIndex lam C) : Set (Fin ambient) :=
  forestSelectedWires global (fun a => FourRosterReplay.isPreparedLeaf a ∧ targetCCZRosterInterval i a.1.val)

/-- The actual selected prepared forest in that CCZ interval before
any Section 10 injection or decoder commands touch it. -/
def targetOriginalCCZBlockColumn {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (columns : ∀ j : Fin (protocolPreparationJobs lam C).length,
      Fin ((protocolPreparationJobs lam C)[j].realCopies depth) →
      (Fin ((protocolPreparationJobs lam C)[j].resourceRows v) → ZMod 2) → ℂ)
    (i : TargetCCZIndex lam C) : QState ambient :=
  forestSelectedProduct global (fun a => FourRosterReplay.isPreparedLeaf a ∧ targetCCZRosterInterval i a.1.val) columns

/-- The Section 10 chronological order is the actual original CCZ root
ledger order transported to the global compiled target instruction indices. -/
def targetOriginalCCZSchedule (lam : ℕ) (C : TargetCircuit) : List (TargetCCZIndex lam C) :=
  (List.finRange (cczRootJobIndices (protocolPreparationJobs lam C)).length).map (targetCCZRootIndexEquiv lam C).symm

theorem targetOriginalCCZSchedule_nodup (lam : ℕ) (C : TargetCircuit) : (targetOriginalCCZSchedule lam C).Nodup :=
  (List.nodup_finRange _).map (targetCCZRootIndexEquiv lam C).symm.injective

theorem targetOriginalCCZSchedule_toFinset (lam : ℕ) (C : TargetCircuit) :
    (targetOriginalCCZSchedule lam C).toFinset = Finset.univ := by
  ext i
  simp only [List.mem_toFinset,Finset.mem_univ,iff_true,targetOriginalCCZSchedule,List.mem_map,List.mem_finRange,true_and]
  exact (targetCCZRootIndexEquiv lam C).symm.surjective i

/-- The target block fold visits the original root ledger in its
literal increasing order. -/
theorem targetOriginalCCZSchedule_root_order (lam : ℕ) (C : TargetCircuit) :
    (targetOriginalCCZSchedule lam C).map (targetCCZRootIndexEquiv lam C) =
      List.finRange (cczRootJobIndices (protocolPreparationJobs lam C)).length := by
  simp only [targetOriginalCCZSchedule,List.map_map,Function.comp_def,Equiv.apply_symm_apply]
  exact List.map_id _

/-- Every frozen CCZ wire is in its original selected interval.
The retained root and every untouched auxiliary occupy copy zero of
their original roster jobs, with identical physical indices. -/
theorem targetFrozenCCZ_footprint_in_block {ambient lam : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      R.roster = B.roster →
      TargetResourceWithin B.place support →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resource i) (support i)) →
      ∀ i : TargetCCZIndex lam C, support i.val ⊆ targetOriginalCCZBlockWires B.place i := by
  intro μ v depth B R hJobs hDepth state order resource support hRoster hWithin hFrozen i w hw
  let j := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
  let root := R.rootAt j
  let P := root.layout
  let jobs := cczGlobalJobs depth root.before root.after
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π jobs P.tapes P.keys
    P.tapes_length P.dataFits P.keysFit
  obtain ⟨_,_,hActive⟩ := targetFrozenResource_ccz_rootIndex i B R hJobs hDepth state (order i.val)
    (resource i.val) (support i.val) (hFrozen i.val)
  have hHere : w ∈ targetFrozenCCZWires P hDepth (j.val*cczDistillationNodes depth) state := hActive ▸ hw
  have hSelected : ∃ a : PreparedRosterAddress v depth jobs, a.2.1.val = 0 ∧ global a = w := by
    rcases hHere with ⟨⟨r,b⟩,rfl⟩ | ⟨⟨p,b⟩,rfl⟩
    · let node := cczTreeRoot hDepth
      let members := cczStateMembers (depth := depth) (j.val*cczDistillationNodes depth) state.verifierState
      exact ⟨cczTreePreparedAddress v depth root.before root.after (node.retainedPacket members r,b),rfl,rfl⟩
    · exact ⟨targetCCZFreshPreparedAddress v depth root.before root.after p b,rfl,rfl⟩
  obtain ⟨a,ha,he⟩ := hSelected
  let hChart : jobs = protocolPreparationJobs lam C := root.jobsEq.symm.trans hJobs
  have hPlace : global a = B.place (transportPreparedRosterAddress hChart a) :=
    preparationRosterWire_transport v depth ambient hChart P.bits P.base P.sourceRounds B.bits B.base B.sourceRounds
      P.π B.perm P.tapes P.keys B.tapes B.keys P.tapes_length B.tapesLength P.dataFits B.dataFits P.keysFit B.keysFit
      (root.rosterEq.trans hRoster) a
  obtain ⟨b,hBefore,hAfter,hEq⟩ := hWithin i.val w hw
  have hab : transportPreparedRosterAddress hChart a = b := B.place.injective (hPlace.symm.trans (he.trans hEq.symm))
  have hb : b.2.1.val = 0 := by
    rw [← hab,(transportPreparedRosterAddress_coordinates hChart a).1]
    exact ha
  exact ⟨b,⟨Or.inr hb,⟨hBefore,hAfter⟩⟩,hEq⟩

/-- Assemble the original accepted Four forest and the actual
chronological Section 10 root actions into the full target input.
Each block's initial column is its original tree seed times its
untouched target auxiliary column. Its physical action outputs the
original frozen target factor and the genuine measured remainder. -/
theorem targetOriginalForest_fold_joint {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let F := B.fourReplay gates reports hSlots
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      let initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
      let _active := Set.range initial ∪ targetActiveFutureWires support 0
      let schedule := targetOriginalCCZSchedule lam C
      let selected := forestSelectedWires B.place FourRosterReplay.isPreparedLeaf
      let W := targetOriginalCCZBlockWires B.place
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resource i) (support i)) →
      (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) →
      TargetResourceWithin B.place support →
      ∀ (tree untouched : TargetCCZIndex lam C → QState ambient)
        (act : TargetCCZIndex lam C → QState ambient → QState ambient),
        (∀ i x, targetOriginalCCZBlockColumn B.place F.preparedLeaf i x = tree i x * untouched i x) →
        (∀ i (external : QState ambient), SupportedAwayFrom (W i) external →
          ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧ SupportedAwayFrom (support i.val) ρ ∧
            act i (fun x => tree i x * (untouched i x * external x)) =
              fun x => resource i.val x * (ρ x * external x)) →
        ∀ (φ history : QState ambient),
          SupportedAwayFrom selected history →
          (∀ x, φ x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf F.preparedLeaf x * history x) →
          TargetInitializedJoint B.place resource support R.π pads (schedule.foldl (fun f j => act j f) φ) := by
  intro μ v depth B hSlots R hJobs hDepth state order pads resource support
    F plans initial active schedule selected W hPerm hRoster hZero hFrozen hSupport hWithin tree untouched act hTree hAct
    φ history hHistory hInput
  let roots := targetOriginalFourRoots v depth lam C
  have hFootprint := targetFrozenCCZ_footprint_in_block B R hJobs hDepth state order resource support hRoster hWithin hFrozen
  let leaf := fun a => a ∈ Set.range roots
  let fixedW := forestSelectedWires B.place leaf
  let fixed := forestSelectedProduct B.place leaf F.preparedLeaf
  let seed := targetOriginalCCZBlockColumn B.place F.preparedLeaf
  let result := fun i : TargetCCZIndex lam C => resource i.val
  have hFixedSubset : fixedW ⊆ selected := by
    rintro w ⟨a,⟨i,hi⟩,hw⟩
    exact ⟨a,hi ▸ targetOriginalFourRoots_prepared v depth lam C i,hw⟩
  have hBlockSubset (i : TargetCCZIndex lam C) : W i ⊆ selected := by
    rintro w ⟨a,ha,hw⟩
    exact ⟨a,ha.1,hw⟩
  have hFixedW := targetOriginalFourWires_frozen B R hJobs hDepth state order resource support hFrozen
  have hActiveSubset : active ⊆ selected := by
    intro w hw
    rcases hw with h | ⟨i,_,hi⟩
    · apply hFixedSubset
      rw [show fixedW = _ from hFixedW]
      exact Or.inl h
    · by_cases hGate : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false
      · apply hFixedSubset
        rw [show fixedW = _ from hFixedW]
        exact Or.inr ⟨⟨i,hGate⟩,hi⟩
      · exact hBlockSubset ⟨i,hGate⟩ (hFootprint ⟨i,hGate⟩ hi)
  have hAway (scope : Set (Fin ambient)) (hSubset : scope ⊆ selected) : SupportedAwayFrom scope history :=
    fun x y h => hHistory x y (fun w hw => h w (fun hs => hw (hSubset hs)))
  obtain ⟨hFixedDisjoint,hDisjoint⟩ := targetOriginalForest_block_disjoint B.place
  have hStep (i : TargetCCZIndex lam C) (external : QState ambient) (h : SupportedAwayFrom (W i) external) :
      ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧ SupportedAwayFrom active ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x) := by
    have hSame : (fun x => seed i x * external x) = fun x => tree i x * (untouched i x * external x) := by
      funext x
      change targetOriginalCCZBlockColumn B.place F.preparedLeaf i x * external x = _
      rw [hTree i x,mul_assoc]
    rw [hSame]
    obtain ⟨ρ,hScoped,hLocal,hProjected⟩ := hAct i external h
    let elsewhere : Set (Fin ambient) := {w | w ∈ active ∧ w ∉ support i.val}
    have hElsewhere : Disjoint (W i) elsewhere := by
      apply Set.disjoint_left.mpr
      rintro w hw ⟨hAct,hOff⟩
      rcases hAct with hInitial | ⟨j,_,hj⟩
      · have hFixedWire : w ∈ fixedW := by
          rw [show fixedW = _ from hFixedW]
          exact Or.inl hInitial
        exact Set.disjoint_left.mp (hFixedDisjoint i) hFixedWire hw
      · by_cases hGate : PhysicalEmitter.gateTag (compiledTargetWord lam C)[j] = false
        · have hFixedWire : w ∈ fixedW := by
            rw [show fixedW = _ from hFixedW]
            exact Or.inr ⟨⟨j,hGate⟩,hj⟩
          exact Set.disjoint_left.mp (hFixedDisjoint i) hFixedWire hw
        · let k : TargetCCZIndex lam C := ⟨j,hGate⟩
          have hne : i ≠ k := fun e => hOff ((congrArg Subtype.val e).symm ▸ hj)
          exact Set.disjoint_left.mp (hDisjoint i k hne) hw (hFootprint k hj)
    have hActiveAway := hLocal.union (hScoped.away_of_disjoint hElsewhere)
    have hActiveSubset' : active ⊆ support i.val ∪ elsewhere := fun w hw => by
      by_cases hw' : w ∈ support i.val
      · exact Or.inl hw'
      · exact Or.inr ⟨hw,hw'⟩
    exact ⟨ρ,hScoped,hActiveAway.of_subset hActiveSubset',hProjected⟩
  obtain ⟨residue,hResidue,_,_,hFold⟩ := fold_preparedBlockProduct_fixed W active fixedW fixed seed result act
    hDisjoint hFixedDisjoint (forestSelectedProduct_within B.place leaf F.preparedLeaf)
    (fun _ => forestSelectedProduct_within B.place _ F.preparedLeaf)
    (fun i x y h => hSupport i.val x y (fun w hw => h w (hFootprint i hw))) hStep
    schedule (targetOriginalCCZSchedule_nodup lam C) ∅ (fun i _ => Finset.notMem_empty _) history
    (hAway active hActiveSubset) (hAway fixedW hFixedSubset) (fun i _ => hAway _ (hBlockSubset i))
  have hBefore : φ = fun x => fixed x * preparedBlockProduct ∅ seed result history x := by
    funext x
    rw [hInput x,targetOriginalForest_partition B.place F.preparedLeaf x]
    simp only [preparedBlockProduct,Finset.notMem_empty]
    exact mul_assoc ..
  have hSchedule : (∅ : Finset (TargetCCZIndex lam C)) ∪ schedule.toFinset = Finset.univ := by
    rw [Finset.empty_union,targetOriginalCCZSchedule_toFinset]
  rw [hBefore,hFold,hSchedule]
  apply targetInitializedJoint_of_fourCCZProduct B hSlots R hJobs hDepth state order pads resource support
    hPerm hZero hFrozen _ residue hResidue
  intro x
  simp only [preparedBlockProduct,Finset.mem_univ,if_pos]
  exact (mul_assoc ..).symm

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedActualReplay


set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate9_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate9_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- A single original passing gate installs its next authenticated table.
At CCZ it also identifies each physical send in the gate's replay. -/
theorem targetSelectedActualReplay_stage
    {context sendContext bank retained roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (b : TargetPadRefinement lam C) (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate9_Width lam C)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let sends (i : TargetCCZIndex lam C) (table : Str) :=
        ∀ u : Fin 10, let k := targetReadGateStart lam C i.val.val+u.val
          let past := V.view x tape (tr.take (start+targetReadGateStart lam C i.val.val+u.val))
          send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,table]),encOpt (some state.verifierState.code)]) =
            input.command split tracks selected gates reports k
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, ((tr.getD (start+j) ([],[])).2.take cap) = (List.ofFn (raw j)).take cap) →
      (∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length) →
      (∀ i : TargetCCZIndex lam C,
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = b.order i.val) →
      (∀ i g, targetRefinedCCZMember b i.val g = selected (i,g)) →
      ∀ (i : Fin (cvqcPrivate9_Last lam C)) (table : Str),
        let s := targetGatePadStateAt R.π split tracks b p i.val i.isLt.le
        targetCompiledLiteralGateCheck R.π split tracks cap b native raw i.val s.live (s.openFuture i).1 →
        TargetSelectedReplayBoundary input selected B.place s (some table) →
        TargetSelectedReplayBoundary input selected B.place (s.advance i)
          (advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) table) ∧
        ∀ h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false, sends ⟨i,h⟩ table := by
  intro x μ v depth view start cap count ctx advance B R hJobs hDepth state initial input keys p sends
    hPerm hRoster hAt hOffset hBounds hLength hGates hReports hRaw hFits hOrder hMember i table s hCheck hCurrent
  have hFrozen := hAt tr (by rw [hLength]; exact Nat.le_add_right ..) (List.prefix_refl tr)
  obtain ⟨chart,hTable,hChart⟩ := hCurrent
  have hTable' : table = tup (chart.rows B.place (padComponents _ ∘ s.live)) := Option.some.inj hTable
  let k := targetReadGateStart lam C i.val
  have hBank : bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup B.roster] := by
    rw [← hRoster]
    exact hFrozen.2.2
  have hGateCases : (∃ q : Fin (cvqcPrivate9_Width lam C), (compiledTargetWord lam C)[i] = .h q) ∨
      ∃ a d e : Fin (cvqcPrivate9_Width lam C), (compiledTargetWord lam C)[i] = .ccz a d e := by
    cases (compiledTargetWord lam C)[i] with
    | h q => exact Or.inl ⟨q,rfl⟩
    | ccz a d e => exact Or.inr ⟨a,d,e,rfl⟩
  rcases hGateCases with ⟨q,hGate⟩ | ⟨a,d,e,hGate⟩
  ·
    have hClock := targetReadRound_hadamard lam C i q hGate
    have hk : k < count := (List.getElem?_eq_some_iff.mp hClock).choose
    have hRound : start+k < tr.length := by rw [hLength]; exact Nat.add_lt_add_left hk start
    let reply := (tr[start+k]'hRound).2.take cap
    have hRawH : reply = (List.ofFn (raw k)).take cap := by
      have h := hRaw k hk
      rwa [List.getD_eq_getElem _ _ hRound] at h
    have hFitsH : 2*(3*7^v) ≤ reply.length := by
      rw [hRawH]
      have h := hFits k hk
      rw [targetReadPadWidth,hClock,targetRoundPadWidth] at h
      simpa only [Nat.one_mul,two_mul] using h
    let fresh : (Report v × Report v) × (Report v × Report v) := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard R.π split tracks b i q hGate)) (s.openFuture i).1
    let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
    have hFresh : fresh = keys.hadamard j := keys.tape_hadamard R.π split tracks b i q hGate
    obtain ⟨next,hStepH,hNext⟩ := targetHadamardStep_fromSelectedTape hContext hHadamard hHStep V lam C tape tr ambient
      split tracks selected i q hGate b native raw (retained view) B R hJobs hDepth state chart s hBank hPerm hChart
      hRound hRawH hFitsH (by
        intro L hL
        have h := B.selectedPadInput_hadamard R hJobs hDepth state initial j L hL
        exact ⟨(congrArg (fun p => padComponents _ p.1) hFresh).trans h.1,
          (congrArg (fun p => padComponents _ p.2) hFresh).trans h.2⟩) hCheck
    refine ⟨⟨next,?_,hNext⟩,?_⟩
    · rw [hGate,hTable']
      change targetVerifierOption (hStep (tup [tup [ctx,unary i.val],tup (chart.rows B.place (padComponents _ ∘ s.live))])) = _
      rw [hStepH,targetVerifierOption_encOpt]
    · intro h
      exact (h (by rw [hGate]; rfl)).elim
  ·
    let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
    have hTime : start+k+10 ≤ tr.length := by
      have hLast := (List.getElem?_eq_some_iff.mp (targetReadRound_ccz lam C i a d e 9 hGate)).choose
      change k+9 < count at hLast
      omega
    let reply (u : ℕ) := ((((tr[start+k+u]?).map Prod.snd).getD []).take cap)
    have hStage (u : Fin 10) : k+u.val < count := (List.getElem?_eq_some_iff.mp (targetReadRound_ccz lam C i a d e u hGate)).choose
    have hRawC (u : Fin 10) : reply u = (List.ofFn (raw (k+u.val))).take cap := by
      have h := hRaw (k+u.val) (hStage u)
      rw [List.getD_eq_getElem?_getD] at h
      dsimp only [reply]
      rw [Nat.add_assoc]
      have hOption (a : Option (Str × Str)) :
          (a.map Prod.snd).getD [] = (a.getD ([],[])).2 := by cases a <;> rfl
      rw [hOption]
      exact h
    have hFitsC (u : Fin 10) : (cczUseReadWord u).length*(3*7^v) ≤ (reply u).length := by
      rw [hRawC u]
      have h := hFits (k+u.val) (hStage u)
      rw [targetReadPadWidth,targetReadRound_ccz lam C i a d e u hGate,targetRoundPadWidth] at h
      rw [cczUseReadWord_width]
      exact h
    have hAtC (past : Transcript) (hp : past ∈ tr :: List.ofFn (fun u : Fin 10 => tr.take (start+k+u.val))) :
        R.stateAt split tracks first cap past = some state ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hFrozen.1,hFrozen.2.2⟩
      · obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hp
        have hu : start+k+u.val ≤ tr.length := by have := u.isLt; omega
        have h := hAt (tr.take (start+k+u.val)) (by rw [List.length_take,Nat.min_eq_left hu]; omega) (List.take_prefix _ _)
        exact ⟨h.1,h.2.2⟩
    have hPad := B.selectedPadInput_ccz R hJobs hDepth state initial j
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz R.π split tracks b j.val ![a,d,e] hGate)) (s.openFuture j.val).1
    have hFresh : fresh = keys.ccz j := keys.tape_ccz R.π split tracks b j a d e hGate
    obtain ⟨hSendC,next,hStepC,hNext⟩ := targetCCZSelectedStep_onLayout hContext hSendContext hRoots hPrepare split tracks
      hCCZ hCStep hCmd hSend V lam C tape tr ambient first offsetBits gates reports j a d e hGate b native raw selected
      B R hJobs hDepth state chart s hRoster hAtC hOffset hBounds hTime hGates hReports hRawC hFitsC
      (fun q => (hPad.1 q).trans (congrArg (fun p => padComponents _ (p.1 q)) hFresh.symm))
      (fun A q => (hPad.2 A q).trans (congrArg (fun p => padComponents _ (p.2 q)) hFresh.symm))
      (hOrder j) (hMember j) hChart hCheck
    refine ⟨⟨next,?_,hNext⟩,?_⟩
    · rw [hGate,hTable']
      change targetVerifierOption (cStep (tup [tup [tup [context view,retained view],unary i.val],
      tup (chart.rows B.place (padComponents _ ∘ s.live))])) = _
      rw [hFrozen.2.1,hStepC,targetVerifierOption_encOpt]
    · intro h u
      rw [hTable']
      exact hSendC u

/-- The original verifier's live replay has the literal fresh pad and
physical chart at every compiled boundary on a strict native path. -/
theorem targetSelectedActualReplay_onStrictTape
    {context sendContext bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (b : TargetPadRefinement lam C) (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C (cvqcPrivate9_Last lam C) ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate9_Width lam C)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let sends (i : TargetCCZIndex lam C) (table : Str) :=
        ∀ u : Fin 10, let k := targetReadGateStart lam C i.val.val+u.val
          let past := V.view x tape (tr.take (start+targetReadGateStart lam C i.val.val+u.val))
          send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,table]),encOpt (some state.verifierState.code)]) =
            input.command split tracks selected gates reports k
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial) →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, ((tr.getD (start+j) ([],[])).2.take cap) = (List.ofFn (raw j)).take cap) →
      (∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length) →
      (∀ i : TargetCCZIndex lam C,
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = b.order i.val) →
      (∀ i g, targetRefinedCCZMember b i.val g = selected (i,g)) →
      targetOriginalPadTapePasses (targetCompiledGatePadCut R.π split tracks b)
        (targetCompiledLiteralGateCheck R.π split tracks cap b native raw) 0 (cvqcPrivate9_Last lam C) p →
      (∀ j (hj : j ≤ cvqcPrivate9_Last lam C),
        TargetSelectedReplayBoundary input selected B.place (targetGatePadStateAt R.π split tracks b p j hj) (replay j)) ∧
      ∀ i : TargetCCZIndex lam C, ∀ table, replay i.val.val = some table → sends i table := by
  intro x μ v depth view start cap count ctx advance replay B R hJobs hDepth state initial input keys p sends
    hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hFits hOrder hMember hPass
  have hSeedKeys : padComponents (Positions v) ∘ (targetGatePadStateAt R.π split tracks b p 0 (Nat.zero_le _)).live = initial := by
    funext q
    exact (padComponents (Positions v)).apply_symm_apply _
  have hBase : TargetSelectedReplayBoundary input selected B.place
      (targetGatePadStateAt R.π split tracks b p 0 (Nat.zero_le _)) (some (seed view)) := by
    refine ⟨targetInitialLiveGeometry v depth lam C,?_,fun _ _ => rfl⟩
    rw [hSeedKeys,hSeed]
  have hStepAt (i : Fin (cvqcPrivate9_Last lam C)) (table : Str)
      (hCurrent : TargetSelectedReplayBoundary input selected B.place (targetGatePadStateAt R.π split tracks b p i.val i.isLt.le) (some table)) :
      let s := targetGatePadStateAt R.π split tracks b p i.val i.isLt.le
      TargetSelectedReplayBoundary input selected B.place (s.advance i)
        (advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) table) ∧
      ∀ h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false, sends ⟨i,h⟩ table := by
    intro s
    exact targetSelectedActualReplay_stage hContext hSendContext hRoots hPrepare split tracks hHadamard hHStep
      hCCZ hCStep hCmd hSend V lam C tape tr ambient first offsetBits gates reports b native raw selected
      B R hJobs hDepth state initial hPerm hRoster hAt hOffset hBounds hLength hGates hReports hRaw hFits hOrder hMember
      i table (targetOriginalPadTapePasses_at R.π split tracks b p _ hPass i) hCurrent
  have hReplay := targetSelectedReplay_onStrictTape input selected B.place R.π split tracks b p ctx (seed view) advance hBase
    (fun i table current => (hStepAt i table current).1)
  refine ⟨hReplay,?_⟩
  intro i table hTable
  have hNow := hReplay i.val.val i.val.isLt.le
  change TargetSelectedReplayBoundary input selected B.place (targetGatePadStateAt R.π split tracks b p i.val.val i.val.isLt.le)
    (replay i.val.val) at hNow
  rw [hTable] at hNow
  exact (hStepAt i.val table hNow).2 i.2

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedPathCommand


set_option autoImplicit false
set_option maxHeartbeats 3950000
set_option maxRecDepth 13500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate10_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- The clipped callback on every strict chronological prefix is the
common physical command determined by the chosen original members. -/
theorem targetSelectedPathCommand_of_replay
    {context bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hSendH : TargetHadamardSendSpec context bounds hadamard) (hSendZ : TargetTerminalSendSpec context bounds terminal)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (b : TargetPadRefinement lam C) (selected : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C (cvqcPrivate10_Last lam C) ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (p : OriginalTargetPadTape R.π split tracks b),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ (r : Fin count) (table : Str), let past := tr.take (start+r.val)
        live past (targetCompletedLogicalGates lam C r.val) = some table →
        V.next (V.view x tape past) =
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape past,table])) →
      (∀ j (hj : j ≤ cvqcPrivate10_Last lam C),
        TargetSelectedReplayBoundary input selected B.place (targetGatePadStateAt R.π split tracks b p j hj) (replay j)) →
      (∀ (i : TargetCCZIndex lam C) (table : Str), replay i.val.val = some table → ∀ u : Fin 10,
        let k := targetReadGateStart lam C i.val.val+u.val
        let past := V.view x tape (tr.take (start+targetReadGateStart lam C i.val.val+u.val))
        send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,table]),encOpt (some state.verifierState.code)]) =
          input.command split tracks selected gates reports k) →
      ∀ r : Fin count,
        V.next (V.view x tape (tr.take (start+r.val))) = input.command split tracks selected gates reports r.val := by
  intro x μ v depth view start cap count ctx advance replay live B R hJobs hDepth state p input
    hPerm hRoster hAt hOffset hBounds hLength hGates hReports hDispatch hReplay hCCZSends r
  let past := tr.take (start+r.val)
  let earlier := targetCompletedLogicalGates lam C r.val
  have hClock : start+r.val ≤ tr.length := by rw [hLength]; exact Nat.add_le_add_left r.isLt.le _
  have hPastLength : past.length = start+r.val := List.length_take_of_le hClock
  have hSaved := hAt past (by rw [hPastLength]; exact Nat.le_add_right ..) (List.take_prefix _ _)
  have hFull := hAt tr (by rw [hLength]; exact Nat.le_add_right ..) (List.prefix_refl tr)
  have hWhole : targetCompletedLogicalGates lam C (tr.length-start) = cvqcPrivate10_Last lam C := by
    rw [hLength,Nat.add_sub_cancel_left]
    apply targetCompletedLogicalGates_after
    exact le_rfl
  have hPartial : targetCompletedLogicalGates lam C (start+r.val-start) = earlier := by
    rw [Nat.add_sub_cancel_left]
  have hEarlier : earlier ≤ cvqcPrivate10_Last lam C := targetCompletedLogicalGates_le lam C _
  have hCurrent := targetActualTypedReplay_take (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare
    split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports (start+r.val)
    B R state hPerm hRoster hJobs hDepth
    (fun history hh => by
      rcases List.mem_cons.mp hh with rfl | h
      · exact hFull
      · rw [List.mem_singleton] at h
        rw [h]
        exact hSaved)
    hOffset hBounds (Nat.le_add_right ..) hClock (by change _ ≤ targetCompletedLogicalGates lam C (tr.length-start); rw [hPartial,hWhole]; exact hEarlier)
  change live past (targetCompletedLogicalGates lam C (start+r.val-start)) =
    ((targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start)) ctx).take
      (targetCompletedLogicalGates lam C (start+r.val-start))).foldl (targetLiveAdvance advance) (some (seed view)) at hCurrent
  rw [hPartial,hWhole] at hCurrent
  have hMatch : live past earlier = replay earlier := hCurrent
  have hBank : bank (V.view x tape past) = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact hSaved.2.2
  have hDesc {d : TargetReadRound} (hd : (targetReadRounds lam C)[r] = d) :
      (targetReadRounds lam C)[r.val]? = some d := List.getElem?_eq_some_iff.mpr ⟨r.isLt,hd⟩
  rcases targetReadRound_cases_at lam C r with ⟨i,q,hGate,hr,hd⟩ | ⟨i,a,d,e,u,hGate,hr,hd⟩ | ⟨i,hr,hd⟩
  · have hI : earlier = i.val := by
      change targetCompletedLogicalGates lam C r.val = i.val
      rw [targetCompletedLogicalGates,hDesc hd]
    obtain ⟨chart,hTable,hPlace⟩ := hReplay i.val i.isLt.le
    let pad := targetGatePadStateAt R.π split tracks b p i.val i.isLt.le
    let keys := padComponents (Positions v) ∘ pad.live
    let table := tup (chart.rows B.place keys)
    have hRead : live past earlier = some table := hMatch.trans ((congrArg replay hI).trans hTable)
    have h := hDispatch r table hRead
    rw [hd] at h
    change V.next (V.view x tape past) = hadamard (TargetReadRound.callbackInput (.hadamard i.val) (tup [V.view x tape past,table])) at h
    change V.next (V.view x tape past) = input.command split tracks selected gates reports r.val
    rw [hr]
    exact h.trans (targetHadamardSend_onSelectedSchedule hContext hSendH V lam C tape past ambient gates reports split tracks
      selected i q hGate B R hJobs hDepth state chart keys hBank hBounds
      ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hGates) ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hReports) hPlace)
  · have hI : earlier = i.val := by
      change targetCompletedLogicalGates lam C r.val = i.val
      rw [targetCompletedLogicalGates,hDesc hd]
    let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
    obtain ⟨chart,hTable,_⟩ := hReplay i.val i.isLt.le
    let pad := targetGatePadStateAt R.π split tracks b p i.val i.isLt.le
    let table := tup (chart.rows B.place (padComponents _ ∘ pad.live))
    have hRead : live past earlier = some table := hMatch.trans ((congrArg replay hI).trans hTable)
    have h := hDispatch r table hRead
    rw [hd] at h
    change V.next (V.view x tape past) = ccz (TargetReadRound.callbackInput (.ccz i.val u) (tup [V.view x tape past,table])) at h
    have hCmd := hCCZSends j table hTable u
    have hCut : start+targetReadGateStart lam C i.val+u.val = start+r.val := by rw [hr,Nat.add_assoc]
    change send (tup [TargetReadRound.callbackInput (.ccz i.val u)
      (tup [V.view x tape (tr.take (start+targetReadGateStart lam C i.val+u.val)),table]),encOpt (some state.verifierState.code)]) =
      input.command split tracks selected gates reports (targetReadGateStart lam C i.val+u.val) at hCmd
    rw [hCut,← hr] at hCmd
    exact h.trans ((hWrap (V.view x tape past) table i.val u).trans (hSaved.2.1 ▸ hCmd))
  · have hI : earlier = cvqcPrivate10_Last lam C := by
      apply targetCompletedLogicalGates_terminal
      rw [hr]
      exact Nat.le_add_right ..
    obtain ⟨chart,hTable,hPlace⟩ := hReplay (cvqcPrivate10_Last lam C) le_rfl
    let pad := targetGatePadStateAt R.π split tracks b p (cvqcPrivate10_Last lam C) le_rfl
    let keys := padComponents (Positions v) ∘ pad.live
    let table := tup (chart.rows B.place keys)
    have hRead : live past earlier = some table := hMatch.trans ((congrArg replay hI).trans hTable)
    have h := hDispatch r table hRead
    rw [hd] at h
    change V.next (V.view x tape past) = terminal (TargetReadRound.callbackInput (.terminalZ i.val) (tup [V.view x tape past,table])) at h
    change V.next (V.view x tape past) = input.command split tracks selected gates reports r.val
    rw [hr]
    exact h.trans (targetTerminalSend_onSelectedSchedule hContext hSendZ V lam C tape past ambient gates reports
      split tracks selected i B R hJobs hDepth state chart keys hBank hBounds
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hReports) hPlace)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedTerminalGuard


set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript

private abbrev cvqcPrivate11_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- The terminal guard on the original pad tape is exactly the original
verifier output after the certified final live replay. -/
theorem targetSelectedTerminalOutput_iff {v depth ambient lam proverWidth : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (V : ClassicalVerifier) (tape : Str) (start : ℕ) (tr : Transcript) (current : Option Str)
    (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length)
    (output : Qubits C.outW.length) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let clock := targetReadGateStart lam C (cvqcPrivate11_Last lam C)
    let final := targetGatePadStateAt π split tracks b p (cvqcPrivate11_Last lam C) le_rfl
    let reply := fun j : Fin C.outW.length => (List.ofFn (raw (clock+j.val))).take cap
    TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr π current →
    TargetSelectedReplayBoundary input selected global final current →
    (∀ j : Fin C.outW.length, (tr.getD (start+clock+j.val) ([],[])).2.take cap = reply j) →
    (∀ j : Fin C.outW.length, 3*7^v ≤ (reply j).length) →
    (V.output (V.view x tape tr) = some (List.ofFn output) ↔
      ∀ j : Fin C.outW.length,
        MeasurementBasis.z.decode v π (padComponents _ (final.remaining.1 (targetOutputSelection lam C hOut j)))
          (nativeRawPacket (reports := 1) (fun r => (reply j).getD r.val false) 0) = some (output j)) := by
  intro x cap clock final reply hOutput hFinal hRaw hFits
  obtain ⟨chart,hTable,_⟩ := hFinal
  let wires := targetTerminalWires lam C
  let pads := padComponents (Positions v) ∘ final.live
  let live := chart.rows global pads
  let place (i : Fin wires.length) (w : Fin (3*7^v)) := global (chart.place (wires[i],w))
  let key (i : Fin wires.length) := pads wires[i]
  have hLive (i : Fin wires.length) : wires[i].val < live.length := by
    simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using wires[i].isLt
  have hRows (i : Fin wires.length) : live[wires[i].val]'(hLive i) = targetLivePacket (place i) (key i) :=
    targetLiveRecords_at _ _ _
  let E : Fin wires.length ≃ Fin C.outW.length := finCongr (targetTerminalWires_length lam C)
  have hReply (i : Fin wires.length) : (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take cap = reply (E i) :=
    hRaw (E i)
  have h := targetFinalOutputOnLiveTable_literalGuard V lam C start tape tr π current hOutput
    live place key hLive hRows (Or.inr hTable) (fun i => reply (E i)) hReply output
  refine h.trans ?_
  rw [hTable]
  have hKey (i : Fin wires.length) : key i = padComponents _ (final.remaining.1 (targetOutputSelection lam C hOut (E i))) := by
    rw [TargetGatePadState.remaining_live_final]
    exact congrArg pads (targetOutputSelection_get lam C hOut i)
  have hPred (i : Fin wires.length) : (if 3*7^v ≤ (reply (E i)).length then
      MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun r => (reply (E i)).getD r.val false) 0)
      else none) = some (output (Fin.cast (targetTerminalWires_length lam C) i)) ↔
      MeasurementBasis.z.decode v π (padComponents _ (final.remaining.1 (targetOutputSelection lam C hOut (E i))))
        (nativeRawPacket (reports := 1) (fun r => (reply (E i)).getD r.val false) 0) = some (output (E i)) := by
    rw [if_pos (hFits _),hKey]
    rfl
  rw [forall_congr' hPred]
  exact ⟨fun h j => by simpa only [E.apply_symm_apply] using h.2 (E.symm j),fun h => ⟨rfl,fun i => h (E i)⟩⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSuccessfulGateRecords


set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 14000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate12_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate12_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Successful gate callbacks uniquely identify both the H and CCZ
gate records using the authenticated old table at each original cut. -/
theorem targetSuccessfulGateRecords_fromLayout
    {context bank retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str} {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hRoots : TargetCCZRootFromViewSpec roots)
    (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let order (i : TargetCCZIndex lam C) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate12_Width lam C))
      (old : Fin (cvqcPrivate12_Last lam C) → RegisterKeys v (cvqcPrivate12_Width lam C))
      (chart : ∀ i : Fin (cvqcPrivate12_Last lam C),
        LivePreparedRoster v depth (cvqcPrivate12_Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C)),
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let Bell (i : TargetHadamardIndex lam C) (q : Fin (cvqcPrivate12_Width lam C)) :=
        decodeBell v R.π (old i.val q) (padComponents _ (keys.hadamard i).1)
          (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn (raw (targetReadGateStart lam C i.val.val))).take cap).getD j.val false) 0)
      let CCZ (i : TargetCCZIndex lam C) (op : Fin 3 ↪ Fin (cvqcPrivate12_Width lam C)) (d : UseDecodedRecord) :=
        let k := targetReadGateStart lam C i.val.val
        let chosen := orderedNativeUseMembers (useDecodedBit d.2.2) (order i)
        let key := targetCCZOriginalUsePads tracks chosen (targetCCZSelectedGateKeys op (old i.val) (keys.ccz i))
        decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
          (targetCCZNativeRawTape v cap (fun s => (native (k+s.val)).outW.length) (fun s => raw (k+s.val)))
      R.roster = B.roster →
      R.stateAt split tracks first cap tr = some state →
      retained view = encOpt (some state.verifierState.code) →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, (tr.getD (start+j) ([],[])).2.take cap = (List.ofFn (raw j)).take cap) →
      (∀ i : Fin (cvqcPrivate12_Last lam C), let g := PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]
        (targetVerifierOption ((if g then cStep else hStep)
          (tup [tup [tup [context view,retained view],unary i.val],tup ((chart i).rows B.place (old i))]))).isSome = true) →
      (∀ (i : TargetHadamardIndex lam C) (q : Fin (cvqcPrivate12_Width lam C)), (compiledTargetWord lam C)[i.val] = .h q →
        (targetReadPadWidth v lam C (targetReadGateStart lam C i.val.val) ≤
          ((List.ofFn (raw (targetReadGateStart lam C i.val.val))).take cap).length) ∧ (Bell i q).isSome = true) ∧
      ∀ (i : TargetCCZIndex lam C) (op : Fin 3 ↪ Fin (cvqcPrivate12_Width lam C)),
        (compiledTargetWord lam C)[i.val] = .ccz (op 0) (op 1) (op 2) →
        (∀ s : Fin 10, let k := targetReadGateStart lam C i.val.val+s.val
          targetReadPadWidth v lam C k ≤ ((List.ofFn (raw k)).take cap).length) ∧
        ∃! d : UseDecodedRecord, CCZ i op d = some d := by
  intro x μ v depth view start cap count order B R hJobs hDepth state initial old chart keys Bell CCZ
    hRoster hState hRetained hBank hOffset hBounds hLength hGates hReports hRaw hAdvance
  have hBank' : bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup B.roster] := by
    rw [← hRoster]
    exact hBank
  constructor
  · intro i q hGate
    let k := targetReadGateStart lam C i.val.val
    have hClock := targetReadRound_hadamard lam C i.val q hGate
    have hk : k < count := (List.getElem?_eq_some_iff.mp hClock).choose
    have hRound : start+k < tr.length := by rw [hLength]; exact Nat.add_lt_add_left hk _
    have hStep := hAdvance i.val
    dsimp only at hStep
    rw [hGate,PhysicalEmitter.gateTag] at hStep
    obtain ⟨hWidth,hDecode⟩ := targetHadamardDecode_onSuccessfulLayout hContext hHadamard hHStep
      V lam C tape tr ambient i q hGate (retained view) B R hJobs hDepth state initial (old i.val) (chart i.val) hBank' hRound hStep
    let reply := (tr[start+k]'hRound).2.take cap
    have hR : reply = (List.ofFn (raw k)).take cap := by
      have h := hRaw k hk
      rwa [List.getD_eq_getElem _ _ hRound] at h
    change 2*(3*7^v) ≤ reply.length at hWidth
    change (decodeBell v R.π (old i.val q) (padComponents _ (keys.hadamard i).1)
      (nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0)).isSome = true at hDecode
    rw [hR] at hWidth hDecode
    exact ⟨by rw [targetReadPadWidth,hClock,targetRoundPadWidth]; simpa only [Nat.one_mul,two_mul] using hWidth,hDecode⟩
  · intro i op hGate
    let k := targetReadGateStart lam C i.val.val
    let reply (u : ℕ) := ((((tr[start+k+u]?).map Prod.snd).getD []).take cap)
    have hClock (u : Fin 10) := targetReadRound_ccz lam C i.val (op 0) (op 1) (op 2) u hGate
    have hStage (u : Fin 10) : k+u.val < count := (List.getElem?_eq_some_iff.mp (hClock u)).choose
    have hTime : start+k+10 ≤ tr.length := by
      have h := hStage 9
      change k+9 < count at h
      omega
    have hStep := hAdvance i.val
    dsimp only at hStep
    rw [hGate,PhysicalEmitter.gateTag,if_pos rfl,hRetained] at hStep
    obtain ⟨hWidth,hDecode⟩ := targetCCZDecode_onSuccessfulLayout hContext hRoots hPrepare split tracks hCCZ hCStep
      V lam C tape tr ambient first offsetBits gates reports i op hGate B R hJobs hDepth state initial (old i.val) (chart i.val)
      hRoster hState hBank hOffset hBounds hTime hGates hReports hStep
    have hR (u : Fin 10) : reply u = (List.ofFn (raw (k+u.val))).take cap := by
      have h := hRaw (k+u.val) (hStage u)
      rw [List.getD_eq_getElem?_getD] at h
      dsimp only [reply]
      rw [Nat.add_assoc]
      have hOption (a : Option (Str × Str)) :
          (a.map Prod.snd).getD [] = (a.getD ([],[])).2 := by cases a <;> rfl
      rw [hOption]
      exact h
    refine ⟨fun u => ?_,?_⟩
    · have h : (cczUseReadWord u).length*(3*7^v) ≤ (reply u).length := hWidth u
      rw [hR u,cczUseReadWord_width] at h
      change targetReadPadWidth v lam C (k+u.val) ≤ ((List.ofFn (raw (k+u.val))).take cap).length
      rw [targetReadPadWidth,hClock u,targetRoundPadWidth]
      exact h
    · let fits (d : UseDecodedRecord) :=
        let chosen := orderedNativeUseMembers (useDecodedBit d.2.2) (order i)
        let key := targetCCZOriginalUsePads tracks chosen (targetCCZSelectedGateKeys op (old i.val) (keys.ccz i))
        decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
          (useBankRawRecord (targetCCZClippedBankReports v (fun s => reply s))) = some d
      have hEq : fits = fun d => CCZ i op d = some d := by
        funext d
        unfold fits CCZ
        rw [show (fun s : Fin 10 => reply s) = fun s : Fin 10 => (List.ofFn (raw (k+s.val))).take cap from funext hR]
        rw [targetCCZClippedBankReports_decode]
      change ∃! d, fits d at hDecode
      rw [hEq] at hDecode
      exact hDecode

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZAuxCipherProduct


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ PauliBinary
open scoped Classical Matrix

private noncomputable def cvqcPrivate13_targetPacketPhase {v : ℕ} (p : Pad (Positions v)) (x : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (x+p.x))

theorem targetCipherBasis_factor {v : ℕ} (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (b : Bool) (x : Report v) :
    cipherBasis v π p b x = cvqcPrivate13_targetPacketPhase p x * cipherBasis v (Equiv.refl _) ⟨0,0⟩ b (rawZIndex π p x) := by
  simp only [cipherBasis,encrypt,cvqcPrivate13_targetPacketPhase,rawZIndex,zero_dotProduct,PauliBinary.sign_zero,add_zero,Equiv.coe_refl,
    Function.comp_id,one_mul]

theorem targetHadamardCipher_factor {v : ℕ} (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (x y : Report v) :
    encryptedHadamardResource v π p q x y = (cvqcPrivate13_targetPacketPhase p x * cvqcPrivate13_targetPacketPhase q y) *
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (rawZIndex π p x) (rawZIndex π q y) := by
  simp only [encryptedHadamardResource,encryptPair,cvqcPrivate13_targetPacketPhase,rawZIndex,PauliBinary.sign_add,zero_dotProduct,
    PauliBinary.sign_zero,add_zero,Equiv.coe_refl,Function.comp_id,one_mul]

private theorem cvqcPrivate13_targetIndexedCipher_factor {v : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (φ : (I → Bool) → ℂ) (x : I → Report v) :
    indexedCipherColumn π p φ x = (∏ i, cvqcPrivate13_targetPacketPhase (p i) (x i)) *
      indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) φ (fun i => rawZIndex π (p i) (x i)) := by
  unfold indexedCipherColumn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc,← Finset.prod_mul_distrib]
  exact congrArg (· * φ b) (Finset.prod_congr rfl fun i _ => targetCipherBasis_factor π (p i) (b i) (x i))

noncomputable def targetCipherCCZAux {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : UseBankAux → Pad (Positions v)) (x : UseBankAux → Report v) : ℂ :=
  targetCCZPreparedAuxColumn π (Sum.elim (fun _ => ⟨0,0⟩) p) (Sum.elim (fun _ => 0) x ∘ useBankPacketIndex.symm)

private def cvqcPrivate13_targetAuxHadamard (p : Fin 4 × Fin 2) : UseBankAux := .inl p
private def cvqcPrivate13_targetAuxLower (p : Fin 3 × Fin 2) : UseBankAux := .inr (.inr p)
private def cvqcPrivate13_targetAuxMember (g : Fin 3) (m : Bool) (p : GadgetMemberEndpoint 2) : UseBankAux :=
  .inr (.inl (g,((m,p.1),p.2)))

private theorem cvqcPrivate13_targetCipherCCZAux_grouped {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : UseBankAux → Pad (Positions v)) (x : UseBankAux → Report v) :
    targetCipherCCZAux π p x =
      (∏ i : Fin 4, encryptedHadamardResource v π (p (cvqcPrivate13_targetAuxHadamard (i,0))) (p (cvqcPrivate13_targetAuxHadamard (i,1)))
        (x (cvqcPrivate13_targetAuxHadamard (i,0))) (x (cvqcPrivate13_targetAuxHadamard (i,1)))) *
      ∏ g : Fin 3, (∏ m : Bool, indexedCipherColumn π (p ∘ cvqcPrivate13_targetAuxMember g m) (decoratedRoutedMember m 0 1)
        (x ∘ cvqcPrivate13_targetAuxMember g m)) * ∏ r : Fin 2, cipherBasis v π (p (cvqcPrivate13_targetAuxLower (g,r))) false (x (cvqcPrivate13_targetAuxLower (g,r))) := by
  let pad := Sum.elim (fun _ : Fin 6 => (⟨0,0⟩ : Pad (Positions v))) p
  let basis := Sum.elim (fun _ : Fin 6 => (0 : Report v)) x ∘ useBankPacketIndex.symm
  have hKey (g : Fin 3) (m : Bool) : pad ∘ targetUseMemberPacket g m = p ∘ cvqcPrivate13_targetAuxMember g m := rfl
  have hBasis (g : Fin 3) (m : Bool) : basis ∘ useBankPacketIndex ∘ targetUseMemberPacket g m = x ∘ cvqcPrivate13_targetAuxMember g m := by
    funext r
    change Sum.elim _ x (useBankPacketIndex.symm (useBankPacketIndex (targetUseMemberPacket g m r))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  change targetCCZPreparedAuxColumn π pad basis = _
  unfold targetCCZPreparedAuxColumn
  simp only [hKey,hBasis]
  congr 1
  · apply Finset.prod_congr rfl
    intro g _
    simp only [pad,basis,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  · apply Finset.prod_congr rfl
    intro g _
    apply congrArg ((∏ member : Bool, indexedCipherColumn π (p ∘ cvqcPrivate13_targetAuxMember g member)
      (decoratedRoutedMember member 0 1) (x ∘ cvqcPrivate13_targetAuxMember g member)) * ·)
    apply Finset.prod_congr rfl
    intro r _
    simp only [pad,basis,Function.comp_apply,Equiv.symm_apply_apply]
    rfl

set_option maxHeartbeats 2100000 in
private theorem cvqcPrivate13_targetCipherCCZAux_factor {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : UseBankAux → Pad (Positions v)) (x : UseBankAux → Report v) :
    targetCipherCCZAux π p x = (∏ i, cvqcPrivate13_targetPacketPhase (p i) (x i)) *
      targetCipherCCZAux (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun i => rawZIndex π (p i) (x i)) := by
  let phase (i : UseBankAux) := cvqcPrivate13_targetPacketPhase (p i) (x i)
  let y (i : UseBankAux) := rawZIndex π (p i) (x i)
  let hh := cvqcPrivate13_targetAuxHadamard
  let zz := cvqcPrivate13_targetAuxLower
  let gg := cvqcPrivate13_targetAuxMember
  have hPhase :
      (∏ i : UseBankAux, phase i) =
        (∏ i : Fin 4, phase (hh (i,0))*phase (hh (i,1))) *
        ∏ g : Fin 3, (∏ m : Bool, ∏ r : GadgetMemberEndpoint 2, phase (gg g m r)) * ∏ r : Fin 2, phase (zz (g,r)) := by
    have hBase : (∏ i : UseBankAux, phase i) =
        (∏ p : Fin 4 × Fin 2, phase (.inl p)) *
        ((∏ p : Fin 3 × GadgetEndpoint 2, phase (.inr (.inl p))) *
        (∏ p : Fin 3 × Fin 2, phase (.inr (.inr p)))) := by
      rw [Fintype.prod_sum_type phase]
      exact congrArg ((∏ p : Fin 4 × Fin 2, phase (.inl p)) * ·)
        (Fintype.prod_sum_type (fun p : (Fin 3 × GadgetEndpoint 2) ⊕ (Fin 3 × Fin 2) => phase (.inr p)))
    have hHF : (∏ p : Fin 4 × Fin 2, phase (.inl p)) =
        ∏ i : Fin 4, phase (hh (i,0))*phase (hh (i,1)) := by
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_two _
    have hGF : (∏ p : Fin 3 × GadgetEndpoint 2, phase (.inr (.inl p))) =
        ∏ g : Fin 3, ∏ m : Bool, ∏ r : GadgetMemberEndpoint 2, phase (gg g m r) := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro g _
      let E : Bool × GadgetMemberEndpoint 2 ≃ GadgetEndpoint 2 := (Equiv.prodAssoc Bool (GadgetMemberSlot 2) (Fin 2)).symm
      have he := E.prod_comp (fun r => phase (.inr (.inl (g,r))))
      rw [Fintype.prod_prod_type] at he
      exact he.symm
    have hZF : (∏ p : Fin 3 × Fin 2, phase (.inr (.inr p))) = ∏ g : Fin 3, ∏ r : Fin 2, phase (zz (g,r)) :=
      Fintype.prod_prod_type _
    rw [hBase,hHF,hGF,hZF]
    exact congrArg ((∏ i : Fin 4, phase (hh (i,0))*phase (hh (i,1))) * ·) (Finset.prod_mul_distrib.symm)
  have hLeft := cvqcPrivate13_targetCipherCCZAux_grouped π p x
  have hRight := cvqcPrivate13_targetCipherCCZAux_grouped (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) y
  change targetCipherCCZAux π p x = (∏ i, phase i) * targetCipherCCZAux (Equiv.refl _) (fun _ => ⟨0,0⟩) y
  rw [hLeft,hRight,hPhase]
  have hH :
      (∏ i : Fin 4, encryptedHadamardResource v π (p (hh (i,0))) (p (hh (i,1))) (x (hh (i,0))) (x (hh (i,1)))) =
        (∏ i : Fin 4, phase (hh (i,0))*phase (hh (i,1))) *
        ∏ i : Fin 4, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (y (hh (i,0))) (y (hh (i,1))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      targetHadamardCipher_factor π (p (hh (i,0))) (p (hh (i,1))) (x (hh (i,0))) (x (hh (i,1)))
  have hG (g : Fin 3) :
      (∏ m : Bool, indexedCipherColumn π (p ∘ gg g m) (decoratedRoutedMember m 0 1) (x ∘ gg g m)) =
        (∏ m : Bool, ∏ r : GadgetMemberEndpoint 2, phase (gg g m r)) *
          ∏ m : Bool, indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)
            (decoratedRoutedMember m 0 1) (y ∘ gg g m) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ =>
      cvqcPrivate13_targetIndexedCipher_factor π (p ∘ gg g m) (decoratedRoutedMember m 0 1) (x ∘ gg g m)
  have hZ (g : Fin 3) :
      (∏ r : Fin 2, cipherBasis v π (p (zz (g,r))) false (x (zz (g,r)))) =
        (∏ r : Fin 2, phase (zz (g,r))) *
        ∏ r : Fin 2, cipherBasis v (Equiv.refl _) ⟨0,0⟩ false (y (zz (g,r))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => targetCipherBasis_factor π (p (zz (g,r))) false (x (zz (g,r)))
  rw [hH]
  conv_lhs =>
    enter [2,2,g]
    rw [hG g,hZ g]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

/-- The clear CCZ auxiliary tensor receives exactly the physical pads
of the original H, decorated CNOT and lower-zero resource packets. -/
theorem targetClearCCZAux_padProduct {v : ℕ} (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (p : TargetCCZAuxPacket → Pad (Positions v)) (x : TargetCCZAuxPacket → Report v) :
    (packetBankPadMatrix π p *ᵥ targetClearCCZAux order) x =
      targetCipherCCZAux π (p ∘ targetCCZFreshAuxRole order) (x ∘ targetCCZFreshAuxRole order) := by
  rw [packetBankPadMatrix_mulVec]
  change (∏ i, cvqcPrivate13_targetPacketPhase (p i) (x i)) *
    targetClearCCZAux order (fun i => rawZIndex π (p i) (x i)) = _
  rw [cvqcPrivate13_targetCipherCCZAux_factor]
  let E := targetCCZFreshAuxRoleEquiv order
  have h : (∏ i, cvqcPrivate13_targetPacketPhase (p (E i)) (x (E i))) = ∏ i, cvqcPrivate13_targetPacketPhase (p i) (x i) :=
    E.prod_comp (fun i => cvqcPrivate13_targetPacketPhase (p i) (x i))
  change _ = (∏ i, cvqcPrivate13_targetPacketPhase (p (E i)) (x (E i))) * _
  rw [h]
  rfl

/-- The physical supplied CCZ column is the selected verified magic
triple times the same original prepared H, CNOT and zero auxiliaries. -/
theorem targetCCZGateFreshPad_originalColumn {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : TargetCCZPhysicalFreshPads v) (order : Fin 3 → Bool) (x : TargetCCZGateFreshBasis v) :
    (targetCCZGateFreshPad π p *ᵥ targetClearCCZFresh order) x =
      authenticatedMagicColumn π (padComponents _ ∘ p.1) x.1 *
      targetCipherCCZAux π ((padComponents _ ∘ p.2) ∘ targetCCZFreshAuxRole order) (x.2 ∘ targetCCZFreshAuxRole order) := by
  rw [targetCCZGateFreshPad_clear_product,targetClearCCZAux_padProduct]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetInitialPadBank


set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate14_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate14_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate14_PadPair (v : ℕ) := Report v × Report v

private structure cvqcPrivate14_TargetInitialPadChart {v : ℕ} (π : Equiv.Perm (Positions v)) {A P : Type}
    (M : P → Matrix A A ℂ) where
  index : Type
  finite : Fintype index
  basis : A ≃ (index → Report v)
  keys : P ≃ (index → Pad (Positions v))
  matrix_eq (p : P) : M p = (@packetBankPadMatrix index finite v π (keys p)).submatrix basis basis

private noncomputable def cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_ofBank {v : ℕ} {I : Type} [Fintype I] (π : Equiv.Perm (Positions v)) :
    cvqcPrivate14_TargetInitialPadChart π (fun p : I → cvqcPrivate14_PadPair v => packetBankPadMatrix π (padComponents _ ∘ p)) where
  index := I
  finite := inferInstance
  basis := Equiv.refl _
  keys := (Equiv.refl I).arrowCongr (padComponents _)
  matrix_eq _ := rfl

private noncomputable def cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_empty {v : ℕ} (π : Equiv.Perm (Positions v)) :
    cvqcPrivate14_TargetInitialPadChart π (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) where
  index := Empty
  finite := inferInstance
  basis := Equiv.ofUnique _ _
  keys := Equiv.ofUnique _ _
  matrix_eq _ := by
    ext x y
    cases x
    cases y
    simp only [Matrix.one_apply_eq,Matrix.submatrix_apply,packetBankPadMatrix_entry_prod,Finset.univ_eq_empty,Finset.prod_empty]

private noncomputable def cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_reindex {v : ℕ} {A B P Q : Type} {π : Equiv.Perm (Positions v)}
    {M : P → Matrix A A ℂ} {N : Q → Matrix B B ℂ}
    (F : cvqcPrivate14_TargetInitialPadChart π N) (E : A ≃ B) (K : P ≃ Q)
    (h : ∀ p, (M p).submatrix E.symm E.symm = N (K p)) : cvqcPrivate14_TargetInitialPadChart π M where
  index := F.index
  finite := F.finite
  basis := E.trans F.basis
  keys := K.trans F.keys
  matrix_eq p := by
    have he := congrArg (fun D : Matrix B B ℂ => D.submatrix E E) ((h p).trans (F.matrix_eq (K p)))
    ext x y
    have he' := congrFun (congrFun he x) y
    simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.trans_apply] at he' ⊢
    exact he'

private noncomputable def cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_prod {v : ℕ} {A B P Q : Type} {π : Equiv.Perm (Positions v)}
    {M : P → Matrix A A ℂ} {N : Q → Matrix B B ℂ}
    (F : cvqcPrivate14_TargetInitialPadChart π M) (J : cvqcPrivate14_TargetInitialPadChart π N) :
    cvqcPrivate14_TargetInitialPadChart π (fun p : P × Q => M p.1 ⊗ₖ N p.2) := by
  letI := F.finite
  letI := J.finite
  refine ⟨F.index ⊕ J.index,inferInstance,
    (F.basis.prodCongr J.basis).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm,
    (F.keys.prodCongr J.keys).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm,?_⟩
  intro p
  rw [F.matrix_eq,J.matrix_eq]
  ext x y
  exact (congrArg (fun D => D (F.basis x.1,J.basis x.2) (F.basis y.1,J.basis y.2))
    (packetBankPadMatrix_sum π (F.keys p.1) (J.keys p.2))).symm

private noncomputable def cvqcPrivate14_targetPairPadChart {v : ℕ} (π : Equiv.Perm (Positions v)) :
    cvqcPrivate14_TargetInitialPadChart π (fun p : cvqcPrivate14_PadPair v × cvqcPrivate14_PadPair v =>
      packetPairPadMatrix v π (padComponents _ p.1) (padComponents _ p.2)) :=
  (cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_ofBank (I := Fin 2) π).cvqcPrivate14_reindex (finTwoArrowEquiv _).symm (finTwoArrowEquiv _).symm fun p => by
    let F := finTwoArrowEquiv (Report v)
    let key := padComponents (Positions v) ∘ (finTwoArrowEquiv (cvqcPrivate14_PadPair v)).symm p
    have h : (packetBankPadMatrix π key).submatrix F.symm F.symm =
        packetPairPadMatrix v π (padComponents _ p.1) (padComponents _ p.2) :=
      packetBankPadMatrix_pair π key
    ext x y
    have he := congrFun (congrFun h (F x)) (F y)
    change (packetBankPadMatrix π key) (F.symm (F x)) (F.symm (F y)) = _ at he
    rw [F.symm_apply_apply,F.symm_apply_apply] at he
    exact he.symm

private noncomputable def cvqcPrivate14_targetFreshPadChart {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (cvqcPrivate14_Last lam C)) :
    cvqcPrivate14_TargetInitialPadChart π (targetGateFreshPad π split tracks b i) := by
  cases hGate : (compiledTargetWord lam C)[i] with
  | h q =>
    exact (cvqcPrivate14_targetPairPadChart π).cvqcPrivate14_reindex (Equiv.cast (targetGateFresh_hadamard v i q hGate))
      (Equiv.cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i q hGate)))
      (targetGateFreshPad_hadamard π split tracks b i q hGate)
  | ccz a d e =>
    let F := (cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_ofBank (I := Fin 3) π).cvqcPrivate14_prod (cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_ofBank (I := TargetCCZAuxPacket) π)
    let op : Fin 3 → Fin (cvqcPrivate14_Width lam C) := ![a,d,e]
    have h : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2) := hGate
    exact F.cvqcPrivate14_reindex (Equiv.cast (targetGateFresh_ccz v i a d e hGate))
      (Equiv.cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π split tracks b i op h)))
      (targetGateFreshPad_ccz π split tracks b i op h)

private noncomputable def cvqcPrivate14_targetFuturePadChart {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    ∀ (h i : ℕ), i+h ≤ cvqcPrivate14_Last lam C → cvqcPrivate14_TargetInitialPadChart π (targetGateFuturePad π split tracks b i h)
  | 0, i, _ => by
    have h : targetGateFuturePad π split tracks b i 0 = (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) := by
      funext p
      rw [targetGateFuturePad]
      ext x y
      cases x
      cases y
      simp only [Matrix.one_apply_eq]
    rw [h]
    exact cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_empty π
  | h+1, i, hi =>
    (cvqcPrivate14_targetFreshPadChart π split tracks b ⟨i,by omega⟩).cvqcPrivate14_prod (cvqcPrivate14_targetFuturePadChart π split tracks b h (i+1) (by omega))

/-- The independent original initialized and unopened ciphertext keys
produce the maximally mixed whole-gate input before the first read. -/
theorem targetChronologicalInitialPad_average {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (ρ : Matrix (targetChronologicalBasis v lam C Unit hOut split tracks 0)
      (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℂ)⁻¹ • (∑ p : OriginalTargetPadTape π split tracks b,
      let D := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0
      D * ρ * Dᴴ) = ρ.trace • nativePacketUniformReference B := by
  intro B
  let P := OriginalTargetPadTape π split tracks b
  let padFintype : Fintype P := inferInstanceAs (Fintype (OriginalTargetPadTape π split tracks b))
  let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
  let F := (cvqcPrivate14_TargetInitialPadChart.cvqcPrivate14_ofBank (I := Fin (cvqcPrivate14_Width lam C)) π).cvqcPrivate14_prod
    (cvqcPrivate14_targetFuturePadChart π split tracks b (cvqcPrivate14_Last lam C) 0 (Nat.zero_add _).le)
  let G : B ≃ (F.index → Report v) × Unit :=
    E.trans (((Equiv.prodAssoc _ _ _).symm).trans (F.basis.prodCongr (Equiv.refl Unit)))
  let _ : Fintype F.index := F.finite
  let D (p : P) := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0
  have hD (p : P) : D p = (packetBankPadMatrix π (F.keys p) ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix G G := by
    have h := targetChronologicalPad_gateAt hOut π split tracks b (1 : Matrix Unit Unit ℂ) p
      0 (Nat.zero_le (cvqcPrivate14_Last lam C)) 0 rfl
    refine h.trans ?_
    ext x y
    let M := packetBankPadMatrix π (padComponents _ ∘ p.1)
    let N := targetGateFuturePad π split tracks b 0 (cvqcPrivate14_Last lam C) p.2
    let x' := E x
    let y' := E y
    have hF := congrArg (fun L => L (x'.1,x'.2.1) (y'.1,y'.2.1)) (F.matrix_eq p)
    change M x'.1 y'.1 * N x'.2.1 y'.2.1 =
      packetBankPadMatrix π (F.keys p) (G x).1 (G y).1 at hF
    change M x'.1 y'.1 * (N x'.2.1 y'.2.1 * (1 : Matrix Unit Unit ℂ) x'.2.2 y'.2.2) =
      packetBankPadMatrix π (F.keys p) (G x).1 (G y).1 * (1 : Matrix Unit Unit ℂ) x'.2.2 y'.2.2
    rw [← mul_assoc,hF]
  simp only [show ∀ p : OriginalTargetPadTape π split tracks b,
    targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0 = _ from hD]
  exact (@packetBankPadMatrix_indexed_average_on B F.index Unit P inferInstance F.finite inferInstance
    inferInstance inferInstance padFintype v π G F.keys ρ).trans (liveReference_reindex_trace_unit G ρ)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPhysicalReadBasis


set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate15_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate15_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private noncomputable def cvqcPrivate15_targetPhysicalFreshReadAt {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (cvqcPrivate15_Last lam C)) (x : Qubits ambient) :
    (g : RealInstr (cvqcPrivate15_Width lam C)) → (compiledTargetWord lam C)[i] = g → targetGateFreshBasis v lam C i
  | .h q,h =>
    let j : TargetHadamardIndex lam C := ⟨i,by rw [h]; rfl⟩
    let read (r : Fin 2) : Report v := fun p => packetBit (x (input.hadamard j (r,finProdFinEquiv p)))
    cast (targetGateFresh_hadamard v i q h).symm (read 0,read 1)
  | .ccz a d e,h =>
    let j : TargetCCZIndex lam C := ⟨i,by simp [h,PhysicalEmitter.gateTag]⟩
    let readRoot (r : Fin 3) : Report v := fun p => packetBit (x (input.root j (r,finProdFinEquiv p)))
    let readFresh (r : TargetCCZAuxPacket) : Report v := fun p => packetBit (x (input.auxiliary j (r,finProdFinEquiv p)))
    cast (targetGateFresh_ccz v i a d e h).symm (readRoot,readFresh)

/-- Read one unopened resource in its own original physical packet
order, on the carried whole-gate basis. -/
noncomputable def targetPhysicalFreshRead {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (cvqcPrivate15_Last lam C)) (x : Qubits ambient) :
    targetGateFreshBasis v lam C i :=
  cvqcPrivate15_targetPhysicalFreshReadAt input i x (compiledTargetWord lam C)[i] rfl

private theorem cvqcPrivate15_targetPhysicalFreshRead_on {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (cvqcPrivate15_Last lam C)) (x : Qubits ambient)
    (g : RealInstr (cvqcPrivate15_Width lam C)) (h : (compiledTargetWord lam C)[i] = g) :
    targetPhysicalFreshRead input i x = cvqcPrivate15_targetPhysicalFreshReadAt input i x g h := by
  cases h
  rfl

theorem targetPhysicalFreshRead_hadamard {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (cvqcPrivate15_Last lam C)) (x : Qubits ambient)
    (q : Fin (cvqcPrivate15_Width lam C)) (h : (compiledTargetWord lam C)[i] = .h q) :
    let j : TargetHadamardIndex lam C := ⟨i,by rw [h]; rfl⟩
    let read (r : Fin 2) : Report v := fun p => packetBit (x (input.hadamard j (r,finProdFinEquiv p)))
    cast (targetGateFresh_hadamard v i q h) (targetPhysicalFreshRead input i x) = (read 0,read 1) := by
  intro j read
  rw [cvqcPrivate15_targetPhysicalFreshRead_on input i x (.h q) h]
  exact (Equiv.cast (targetGateFresh_hadamard v i q h)).apply_symm_apply (read 0,read 1)

theorem targetPhysicalFreshRead_ccz {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (cvqcPrivate15_Last lam C)) (x : Qubits ambient)
    (a d e : Fin (cvqcPrivate15_Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    let j : TargetCCZIndex lam C := ⟨i,by simp [h,PhysicalEmitter.gateTag]⟩
    let readRoot (r : Fin 3) : Report v := fun p => packetBit (x (input.root j (r,finProdFinEquiv p)))
    let readFresh (r : TargetCCZAuxPacket) : Report v := fun p => packetBit (x (input.auxiliary j (r,finProdFinEquiv p)))
    cast (targetGateFresh_ccz v i a d e h) (targetPhysicalFreshRead input i x) = (readRoot,readFresh) := by
  intro j readRoot readFresh
  rw [cvqcPrivate15_targetPhysicalFreshRead_on input i x (.ccz a d e) h]
  exact (Equiv.cast (targetGateFresh_ccz v i a d e h)).apply_symm_apply (readRoot,readFresh)

/-- The physical unopened packet coordinates, assembled in original
compiler order, depend only on the placed resource geometry. -/
noncomputable def targetPhysicalFutureRead {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x : Qubits ambient) :
    (i h : ℕ) → i+h ≤ cvqcPrivate15_Last lam C → targetGateFutureBasis v lam C i h
  | _,0,_ => ()
  | i,h+1,fit =>
    (targetPhysicalFreshRead input ⟨i,by omega⟩ x,targetPhysicalFutureRead input x (i+1) h (by omega))

/-- The exact initialized live and unopened original physical packet
positions before the first literal target read. -/
noncomputable def targetPhysicalInitialRead {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x : Qubits ambient) :
    TargetGateBoundaryBasis v lam C Unit 0 :=
  (fun r p => packetBit (x (input.initial (r,finProdFinEquiv p))),
    targetPhysicalFutureRead input x 0 (cvqcPrivate15_Last lam C) (by simp),())

private theorem cvqcPrivate15_targetPhysicalFutureRead_fresh_eq {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x y : Qubits ambient) (i n : ℕ)
    (hFit : i+n ≤ cvqcPrivate15_Last lam C) (hRead : targetPhysicalFutureRead input x i n hFit = targetPhysicalFutureRead input y i n hFit)
    (j : Fin (cvqcPrivate15_Last lam C)) (hStart : i ≤ j.val) (hEnd : j.val < i+n) :
    targetPhysicalFreshRead input j x = targetPhysicalFreshRead input j y := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    let k : Fin (cvqcPrivate15_Last lam C) := ⟨i,by omega⟩
    have hFit' : i+1+n ≤ cvqcPrivate15_Last lam C := by omega
    change (targetPhysicalFreshRead input k x,targetPhysicalFutureRead input x (i+1) n hFit') =
      (targetPhysicalFreshRead input k y,targetPhysicalFutureRead input y (i+1) n hFit') at hRead
    by_cases he : j.val = i
    · have hj : j = k := Fin.ext he
      rw [hj]
      exact congrArg Prod.fst hRead
    · exact ih (i+1) hFit' (congrArg Prod.snd hRead) (by omega) (by omega)

/-- Physical target wires used by its initially loaded zero and fresh
packet bank. The rest of the actual prover state remains in the carried
reference register. -/
def TargetSelectedPhysicalInput.initialWires {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) : Set (Fin ambient) :=
  Set.range input.initial ∪
    ({w | ∃ i, w ∈ Set.range (input.hadamard i)} ∪
      ({w | ∃ i, w ∈ Set.range (input.root i)} ∪ {w | ∃ i, w ∈ Set.range (input.auxiliary i)}))

/-- The bit basis of the original prover wires outside the loaded
initial target register. -/
abbrev TargetInitialOutside {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) := {w : Fin ambient // w ∉ input.initialWires} → Bool

noncomputable def targetInitialOutsideMass {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (reference : TargetInitialOutside input → ℂ) : ℝ :=
  ∑ r, ‖reference r‖^2

/-- The original full target read depends only on the physical wires of
its loaded packet bank. -/
theorem targetPhysicalInitialRead_eq_on_wires {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x y : Qubits ambient)
    (h : ∀ w ∈ input.initialWires, x w = y w) :
    targetPhysicalInitialRead input x = targetPhysicalInitialRead input y := by
  have hFresh (i : Fin (cvqcPrivate15_Last lam C)) : targetPhysicalFreshRead input i x = targetPhysicalFreshRead input i y := by
    cases hGate : (compiledTargetWord lam C)[i] with
    | h q =>
      let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
      apply (Equiv.cast (targetGateFresh_hadamard v i q hGate)).injective
      change cast (targetGateFresh_hadamard v i q hGate) (targetPhysicalFreshRead input i x) =
        cast (targetGateFresh_hadamard v i q hGate) (targetPhysicalFreshRead input i y)
      rw [targetPhysicalFreshRead_hadamard input i x q hGate,targetPhysicalFreshRead_hadamard input i y q hGate]
      have hw (r : Fin 2) (p : Positions v) :
          x (input.hadamard j (r,finProdFinEquiv p)) = y (input.hadamard j (r,finProdFinEquiv p)) :=
        h _ (Or.inr (Or.inl ⟨j,⟨(r,finProdFinEquiv p),rfl⟩⟩))
      exact Prod.ext (funext fun p => congrArg packetBit (hw 0 p)) (funext fun p => congrArg packetBit (hw 1 p))
    | ccz a d e =>
      let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
      apply (Equiv.cast (targetGateFresh_ccz v i a d e hGate)).injective
      change cast (targetGateFresh_ccz v i a d e hGate) (targetPhysicalFreshRead input i x) =
        cast (targetGateFresh_ccz v i a d e hGate) (targetPhysicalFreshRead input i y)
      rw [targetPhysicalFreshRead_ccz input i x a d e hGate,targetPhysicalFreshRead_ccz input i y a d e hGate]
      refine Prod.ext (funext fun r => funext fun p => ?_) (funext fun r => funext fun p => ?_)
      · exact congrArg packetBit (h _ (Or.inr (Or.inr (Or.inl ⟨j,⟨(r,finProdFinEquiv p),rfl⟩⟩))))
      · exact congrArg packetBit (h _ (Or.inr (Or.inr (Or.inr ⟨j,⟨(r,finProdFinEquiv p),rfl⟩⟩))))
  have hFuture (n i : ℕ) (hFit : i+n ≤ cvqcPrivate15_Last lam C) :
      targetPhysicalFutureRead input x i n hFit = targetPhysicalFutureRead input y i n hFit := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      let j : Fin (cvqcPrivate15_Last lam C) := ⟨i,by omega⟩
      have hTail : i+1+n ≤ cvqcPrivate15_Last lam C := by omega
      exact Prod.ext (hFresh j) (ih (i+1) hTail)
  have hLive (r : Fin (cvqcPrivate15_Width lam C)) (p : Positions v) :
      x (input.initial (r,finProdFinEquiv p)) = y (input.initial (r,finProdFinEquiv p)) :=
    h _ (Or.inl ⟨(r,finProdFinEquiv p),rfl⟩)
  exact Prod.ext (funext fun r => funext fun p => congrArg packetBit (hLive r p))
    (Prod.ext (hFuture (cvqcPrivate15_Last lam C) 0 (by simp)) rfl)

private theorem cvqcPrivate15_targetPacketBit_injective : Function.Injective packetBit := by
  intro x y h
  cases x <;> cases y <;> simp [packetBit] at h ⊢

/-- The initialized ciphertext read and the untouched outside bits
together distinguish every joint physical basis state. -/
theorem targetPhysicalInitialRead_joint_injective {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) :
    let outside (x : Qubits ambient) (w : {w : Fin ambient // w ∉ input.initialWires}) := x w.val
    Function.Injective (fun x => (targetPhysicalInitialRead input x,outside x)) := by
  intro outside x y h
  have hCore : targetPhysicalInitialRead input x = targetPhysicalInitialRead input y := congrArg Prod.fst h
  have hRest : outside x = outside y := congrArg Prod.snd h
  have hLive := congrArg Prod.fst hCore
  have hFuture := congrArg (Prod.fst ∘ Prod.snd) hCore
  have hFresh (i : Fin (cvqcPrivate15_Last lam C)) : targetPhysicalFreshRead input i x = targetPhysicalFreshRead input i y :=
    cvqcPrivate15_targetPhysicalFutureRead_fresh_eq input x y 0 (cvqcPrivate15_Last lam C) (by simp) hFuture i (Nat.zero_le _) (by simp)
  have hHadamard (i : TargetHadamardIndex lam C) (r : Fin 2) (w : Fin (3*7^v)) :
      x (input.hadamard i (r,w)) = y (input.hadamard i (r,w)) := by
    have hGate : ∃ q, (compiledTargetWord lam C)[i.val] = .h q := by
      cases hg : (compiledTargetWord lam C)[i.val] with
      | h q => exact ⟨q,rfl⟩
      | ccz a d e => have hi := i.2; rw [hg] at hi; contradiction
    obtain ⟨q,hGate⟩ := hGate
    have hCast := congrArg (cast (targetGateFresh_hadamard v i.val q hGate)) (hFresh i.val)
    rw [targetPhysicalFreshRead_hadamard input i.val x q hGate,targetPhysicalFreshRead_hadamard input i.val y q hGate] at hCast
    let word (φ : Qubits ambient) (r : Fin 2) : Report v :=
      fun p => packetBit (φ (input.hadamard i (r,finProdFinEquiv p)))
    have hWord : word x r = word y r := by
      fin_cases r
      · exact congrArg Prod.fst hCast
      · exact congrArg Prod.snd hCast
    have hBit := congrFun hWord (finProdFinEquiv.symm w)
    change packetBit (x (input.hadamard i (r,finProdFinEquiv (finProdFinEquiv.symm w)))) = _ at hBit
    exact cvqcPrivate15_targetPacketBit_injective (by simpa only [word,Equiv.apply_symm_apply] using hBit)
  have hCCZ (i : TargetCCZIndex lam C) :
      (∀ p, x (input.root i p) = y (input.root i p)) ∧ (∀ p, x (input.auxiliary i p) = y (input.auxiliary i p)) := by
    have hGate : ∃ a d e, (compiledTargetWord lam C)[i.val] = .ccz a d e := by
      cases hg : (compiledTargetWord lam C)[i.val] with
      | h q => exact (i.2 (by simp [hg,PhysicalEmitter.gateTag])).elim
      | ccz a d e => exact ⟨a,d,e,rfl⟩
    obtain ⟨a,d,e,hGate⟩ := hGate
    have hCast := congrArg (cast (targetGateFresh_ccz v i.val a d e hGate)) (hFresh i.val)
    rw [targetPhysicalFreshRead_ccz input i.val x a d e hGate,targetPhysicalFreshRead_ccz input i.val y a d e hGate] at hCast
    let root (φ : Qubits ambient) (r : Fin 3) : Report v :=
      fun p => packetBit (φ (input.root i (r,finProdFinEquiv p)))
    let fresh (φ : Qubits ambient) (r : TargetCCZAuxPacket) : Report v :=
      fun p => packetBit (φ (input.auxiliary i (r,finProdFinEquiv p)))
    have hRoot : root x = root y := congrArg Prod.fst hCast
    have hAux : fresh x = fresh y := congrArg Prod.snd hCast
    constructor
    · rintro ⟨r,w⟩
      have hBit := congrFun (congrFun hRoot r) (finProdFinEquiv.symm w)
      exact cvqcPrivate15_targetPacketBit_injective (by simpa only [root,Equiv.apply_symm_apply] using hBit)
    · rintro ⟨r,w⟩
      have hBit := congrFun (congrFun hAux r) (finProdFinEquiv.symm w)
      exact cvqcPrivate15_targetPacketBit_injective (by simpa only [fresh,Equiv.apply_symm_apply] using hBit)
  funext w
  by_cases hw : w ∈ input.initialWires
  · rcases hw with ⟨⟨r,p⟩,rfl⟩ | ⟨i,⟨⟨r,p⟩,rfl⟩⟩ | ⟨i,⟨p,rfl⟩⟩ | ⟨i,⟨p,rfl⟩⟩
    · have hBit := congrFun (congrFun hLive r) (finProdFinEquiv.symm p)
      change packetBit (x (input.initial (r,finProdFinEquiv (finProdFinEquiv.symm p)))) =
        packetBit (y (input.initial (r,finProdFinEquiv (finProdFinEquiv.symm p)))) at hBit
      exact cvqcPrivate15_targetPacketBit_injective (by simpa only [Equiv.apply_symm_apply] using hBit)
    · exact hHadamard i r p
    · exact (hCCZ i).1 p
    · exact (hCCZ i).2 p
  · exact congrFun hRest ⟨w,hw⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSelectedGuardActual


set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate16_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate16_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Every strict native target path follows the corresponding physical
selected schedule in the original verifier and returns its literal
sample. Arbitrary unused reply bits stay in the original transcript. -/
theorem targetSelectedGuard_onActualLayout
    {context sendContext bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {hadamard ccz terminal : Str → Str} {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hSeedSpec : TargetInitialFromViewSpec context seed)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hSendH : TargetHadamardSendSpec context bounds hadamard) (hSendZ : TargetTerminalSendSpec context bounds terminal)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (b : TargetPadRefinement lam C) (native : ℕ → RoundStep proverWidth) (msg : ℕ → Str)
    (raw : ∀ k, Qubits (native k).outW.length) (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (output : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let n := cvqcPrivate16_Last lam C
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C n ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate16_Width lam C)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let Rpath := targetNativePauliPath R.π cap b output native msg raw
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial) →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, (tr.getD (start+j) ([],[])).2.take cap = (List.ofFn (raw j)).take cap) →
      (∀ r : Fin count, ∀ table : Str, let past := tr.take (start+r.val)
        live past (targetCompletedLogicalGates lam C r.val) = some table →
        V.next (V.view x tape past) =
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape past,table])) →
      TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (replay n) →
      (∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length) →
      (∀ i : TargetCCZIndex lam C,
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = b.order i.val) →
      (∀ i g, targetRefinedCCZMember b i.val g = selected (i,g)) →
      Rpath.passes 0 count (targetOriginalNativeReadPadTapeEquiv hOut R.π split tracks b p).1 →
      V.output view = some (List.ofFn output) ∧
      ∀ r : Fin count, V.next (V.view x tape (tr.take (start+r.val))) = input.command split tracks selected gates reports r.val := by
  intro x μ v depth view start cap count n ctx advance replay live B R hJobs hDepth state initial input keys p Rpath
    hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hDispatch hOutput hFits hOrder hMember hPass
  obtain ⟨hGate,hTerminal⟩ := (targetOriginalNativeReadPadTapeEquiv_literalGuard hOut R.π split tracks cap b output native msg raw hFits p).mp hPass
  obtain ⟨hReplay,hSends⟩ := targetSelectedActualReplay_onStrictTape hContext hSendContext hRoots hPrepare split tracks hHadamard hHStep
    hCCZ hCStep hCmd hSend V lam C tape tr ambient first offsetBits gates reports b native raw selected B R hJobs hDepth state initial
    hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hFits hOrder hMember hGate
  constructor
  · let j := targetReadGateStart lam C n
    have hReply (i : Fin C.outW.length) : let k := Fin.cast (targetTerminalWires_length lam C).symm i
        (tr.getD (start+j+i.val) ([],[])).2.take cap = (List.ofFn (raw (j+i.val))).take cap := by
      intro k
      have hk : j+i.val < count := (List.getElem?_eq_some_iff.mp (targetReadRound_terminal lam C k)).choose
      rw [Nat.add_assoc]
      exact hRaw _ hk
    have hRead (i : Fin C.outW.length) : 3*7^v ≤ ((List.ofFn (raw (j+i.val))).take cap).length := by
      let k := Fin.cast (targetTerminalWires_length lam C).symm i
      have h := targetReadRound_terminal lam C k
      have hk : j+i.val < count := (List.getElem?_eq_some_iff.mp h).choose
      have hf := hFits (j+i.val) hk
      change ((targetReadRounds lam C)[j+i.val]?) = _ at h
      rw [targetReadPadWidth,h,targetRoundPadWidth] at hf
      exact hf
    have hFinal := targetSelectedTerminalOutput_iff hOut R.π split tracks b p input selected B.place V tape start tr (replay n)
      native raw output hOutput (hReplay n le_rfl) hReply hRead
    refine hFinal.mpr (fun i => ?_)
    let s := targetGatePadStateAt R.π split tracks b p n le_rfl
    have hPad : s.remaining.1 = (targetOriginalPadTapeEquiv (targetCompiledGatePadCut R.π split tracks b) 0 n p).1 :=
      targetGatePadStateAt_remaining_live p n le_rfl
    change MeasurementBasis.z.decode v R.π (padComponents _ (s.remaining.1 (targetOutputSelection lam C hOut i))) _ = _
    rw [hPad]
    exact hTerminal i
  · exact targetSelectedPathCommand_of_replay hContext hSeedSpec hRoots hPrepare split tracks hHadamard hHStep hCCZ hCStep hSendH hSendZ hWrap
      V lam C tape tr ambient first offsetBits gates reports b selected B R hJobs hDepth state p
      hPerm hRoster hAt hOffset hBounds hLength hGates hReports hDispatch hReplay hSends

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetSuccessfulRefinement


set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 18500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate17_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate17_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- One original accepted target transcript has all scheduled report
widths and exactly one strict record on its original physical key tape. -/
theorem targetSuccessfulRefinement_of_actualOutput
    {context sendContext bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hSeedSpec : TargetInitialFromViewSpec context seed)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (native : ℕ → RoundStep proverWidth) (msg : ℕ → Str) (raw : ∀ k, Qubits (native k).outW.length)
    (output : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let n := cvqcPrivate17_Last lam C
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C n ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
    let order (i : TargetCCZIndex lam C × Fin 3) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C offsetBits tape) i.2
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate17_Width lam C)),
      let keys := B.selectedPadInput R hJobs hDepth state initial
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial) →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, (tr.getD (start+j) ([],[])).2.take cap = (List.ofFn (raw j)).take cap) →
      TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (replay n) →
      V.output view = some (List.ofFn output) →
      (∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length) ∧
      ∃! d : TargetStrictGateTape lam C,
        let b := (d.withOutput output).padRefinement order
        let Rpath := targetNativePauliPath R.π cap b output native msg raw
        let p := keys.tape R.π split tracks b
        Rpath.passes 0 count (targetOriginalNativeReadPadTapeEquiv hOut R.π split tracks b p).1 := by
  intro x μ v depth view start cap count n ctx advance replay order B R hJobs hDepth state initial keys
    hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hOutput hAccept
  have hClock : start ≤ tr.length := by rw [hLength]; exact Nat.le_add_right ..
  have hFrozen := hAt tr hClock (List.prefix_refl tr)
  have hDone : targetCompletedLogicalGates lam C (tr.length-start) = n := by
    rw [hLength,Nat.add_sub_cancel_left]
    exact targetCompletedLogicalGates_after lam C _ le_rfl
  obtain ⟨hTyped,_,hPresent⟩ := targetActualTypedReplay_layout (retained := retained) hContext hSeedSpec hHadamard hHStep
    hRoots hPrepare split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports B R state
    hPerm hRoster hJobs hDepth hFrozen.1 hFrozen.2.1 hFrozen.2.2 hOffset hBounds hClock
  change (∀ i ≤ targetCompletedLogicalGates lam C (tr.length-start), ∀ t ∈
    ((targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start)) ctx).take i).foldl
      (targetLiveAdvance advance) (some (seed view)), _) at hTyped
  change ((((targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start)) ctx).take
    (targetCompletedLogicalGates lam C (tr.length-start))).foldl (targetLiveAdvance advance) (some (seed view))).isSome = true →
    ∀ i ≤ targetCompletedLogicalGates lam C (tr.length-start), _) at hPresent
  rw [hDone] at hTyped hPresent
  have hAll : ∀ i ≤ n, (replay i).isSome = true := by
    apply hPresent
    change (replay n).isSome = true
    cases h : replay n with
    | none => exact False.elim (by rw [hOutput.1 h] at hAccept; contradiction)
    | some _ => rfl
  have hHave (j : Fin (n+1)) : ∃ table, replay j.val = some table :=
    Option.isSome_iff_exists.mp (hAll j.val (Nat.le_of_lt_succ j.isLt))
  choose table hTable using hHave
  have hCharts (j : Fin (n+1)) :
      ∃ (chart : LivePreparedRoster v depth (cvqcPrivate17_Width lam C) (targetInstructionRosterBase lam C j.val) (protocolPreparationJobs lam C))
        (old : RegisterKeys v (cvqcPrivate17_Width lam C)), table j = tup (chart.rows B.place old) := by
    exact hTyped j.val (Nat.le_of_lt_succ j.isLt) (table j) (by change table j ∈ replay j.val; rw [hTable j]; simp)
  choose chart old hRows using hCharts
  have hMove (i : Fin n) : advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val])
      (table i.castSucc) = some (table i.succ) :=
    targetLiveCompiledTrajectory_step_at lam C ctx (seed view) n i i.isLt _ _ (hTable i.castSucc) (hTable i.succ)
  obtain ⟨hBell,hCCZRecord⟩ := targetSuccessfulGateRecords_fromLayout hContext hRoots hPrepare split tracks hHadamard hHStep hCCZ hCStep
    V lam C tape tr ambient first offsetBits gates reports native raw B R hJobs hDepth state initial
    (fun i => old i.castSucc) (fun i => chart i.castSucc) hRoster hFrozen.1 hFrozen.2.1 hFrozen.2.2 hOffset hBounds
    hLength hGates hReports hRaw (by
      intro i g
      have h := hMove i
      rw [hRows i.castSucc] at h
      exact congrArg Option.isSome h)
  have hTerminal := targetTerminalDecode_onSuccessfulLayout hOut R.π B.place (chart (Fin.last n)) (old (Fin.last n))
    V tape start tr (replay n) output hOutput ((hTable (Fin.last n)).trans (congrArg some (hRows (Fin.last n)))) hAccept
  have hTerminal' (j : Fin C.outW.length) :
      3*7^v ≤ ((List.ofFn (raw (targetReadGateStart lam C n+j.val))).take cap).length ∧
      MeasurementBasis.z.decode v R.π (old (Fin.last n) (targetOutputSelection lam C hOut j))
        (nativeRawPacket (reports := 1) (fun r => ((List.ofFn (raw (targetReadGateStart lam C n+j.val))).take cap).getD r.val false) 0) =
        some (output j) := by
    let l := Fin.cast (targetTerminalWires_length lam C).symm j
    have hj : targetReadGateStart lam C n+j.val < count := (List.getElem?_eq_some_iff.mp (targetReadRound_terminal lam C l)).choose
    let reply := (tr.getD (start+targetReadGateStart lam C n+j.val) ([],[])).2.take cap
    have hR : reply = (List.ofFn (raw (targetReadGateStart lam C n+j.val))).take cap := by
      dsimp only [reply]
      rw [Nat.add_assoc]
      exact hRaw _ hj
    have h := hTerminal j
    change 3*7^v ≤ reply.length ∧
      MeasurementBasis.z.decode v R.π (old (Fin.last n) (targetOutputSelection lam C hOut j))
        (nativeRawPacket (reports := 1) (fun r => reply.getD r.val false) 0) = some (output j) at h
    rw [hR] at h
    exact h
  have hFits (j : ℕ) (hj : j < count) : targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length := by
    let r : Fin count := ⟨j,hj⟩
    rcases targetReadRound_cases_at lam C r with ⟨i,q,hGate,hr,_⟩ | ⟨i,a,d,e,u,hGate,hr,_⟩ | ⟨i,hr,_⟩
    · change j = _ at hr
      rw [hr]
      exact (hBell ⟨i,by rw [hGate]; rfl⟩ q hGate).1
    · change j = _ at hr
      rw [hr]
      let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
      exact (hCCZRecord ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩ op hGate).1 u
    · change j = _ at hr
      rw [hr,targetReadPadWidth,targetReadRound_terminal lam C i,targetRoundPadWidth]
      exact (hTerminal' (Fin.cast (targetTerminalWires_length lam C) i)).1
  refine ⟨hFits,?_⟩
  let input := B.selectedPhysicalInput R hJobs hDepth state
  let book (d : TargetStrictGateTape lam C) := (d.withOutput output).padRefinement order
  let selected (d : TargetStrictGateTape lam C) (i : TargetCCZIndex lam C × Fin 3) := targetRefinedCCZMember (book d) i.1.val i.2
  let p (d : TargetStrictGateTape lam C) := keys.tape R.π split tracks (book d)
  let atPad (d : TargetStrictGateTape lam C) (j : Fin (n+1)) := targetGatePadStateAt R.π split tracks (book d) (p d) j.val (Nat.le_of_lt_succ j.isLt)
  let valid (d : TargetStrictGateTape lam C) (j : Fin (n+1)) :=
    TargetSelectedReplayBoundary input (selected d) B.place (atPad d j) (replay j.val)
  let gateTest (d : TargetStrictGateTape lam C) (i : Fin n) :=
    let s := atPad d i.castSucc
    targetCompiledLiteralGateCheck R.π split tracks cap (book d) native raw i.val s.live (s.openFuture i).1
  have hKeys (d : TargetStrictGateTape lam C) (j : Fin (n+1)) (h : valid d j) :
      padComponents (Positions v) ∘ (atPad d j).live = old j := by
    obtain ⟨L,hRows',_⟩ := h
    apply targetLiveRecords_keys_eq (B.place ∘ L.place) (B.place ∘ (chart j).place)
    exact Option.some.inj (hRows'.symm.trans ((hTable j).trans (congrArg some (hRows j))))
  have hOrder (d : TargetStrictGateTape lam C) (i : TargetCCZIndex lam C) :
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = (book d).order i.val := by
    funext g
    exact ((d.withOutput output).padRefinement_order order i g).symm
  have hHCheck (d : TargetStrictGateTape lam C) (i : TargetHadamardIndex lam C)
      (q : Fin (cvqcPrivate17_Width lam C)) (hGate : (compiledTargetWord lam C)[i.val] = .h q) (h : valid d i.val.castSucc) :
      gateTest d i.val ↔
        decodeBell v R.π (old i.val.castSucc q) (padComponents _ (keys.hadamard i).1)
          (nativeBellRawPair (pairs := 1) (fun r => ((List.ofFn (raw (targetReadGateStart lam C i.val.val))).take cap).getD r.val false) 0) =
          some (d.1 i) := by
    let s := atPad d i.val.castSucc
    let fresh : (Report v × Report v) × (Report v × Report v) := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard R.π split tracks (book d) i.val q hGate)) (s.openFuture i.val).1
    have hFresh : fresh = keys.hadamard i := keys.tape_hadamard R.π split tracks (book d) i.val q hGate
    have hOld := congrFun (hKeys d i.val.castSucc h) q
    have hb := (d.withOutput output).padRefinement_hadamard order i
    unfold gateTest
    rw [targetCompiledLiteralGateCheck_at R.π split tracks cap (book d) native raw i.val s (.h q) hGate]
    change (decodeBell v R.π (padComponents _ (s.live q)) (padComponents _ fresh.1) _ = some ((book d).hadamard i.val)) ↔ _
    rw [show padComponents _ (s.live q) = old i.val.castSucc q from hOld,hFresh,show (book d).hadamard i.val = d.1 i from hb]
  have hCCheck (d : TargetStrictGateTape lam C) (i : TargetCCZIndex lam C) (a e f : Fin (cvqcPrivate17_Width lam C))
      (hGate : (compiledTargetWord lam C)[i.val] = .ccz a e f) (h : valid d i.val.castSucc) :
      let k := targetReadGateStart lam C i.val.val
      let operand := targetCCZOperandEmbedding lam C i.val ![a,e,f] hGate
      let member := orderedNativeUseMembers (useDecodedBit (d.2 i).2.2)
        (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape))
      let key := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (old i.val.castSucc) (keys.ccz i))
      gateTest d i.val ↔ decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
        (targetCCZNativeRawTape v cap (fun s => (native (k+s.val)).outW.length) (fun s => raw (k+s.val))) = some (d.2 i) := by
    intro k operand member key
    let s := atPad d i.val.castSucc
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz R.π split tracks (book d) i.val ![a,e,f] hGate)) (s.openFuture i.val).1
    have hFresh : fresh = keys.ccz i := keys.tape_ccz R.π split tracks (book d) i a e f hGate
    have hOld : padComponents (Positions v) ∘ s.live = old i.val.castSucc := hKeys d i.val.castSucc h
    have hD : (book d).ccz i.val = d.2 i := (d.withOutput output).padRefinement_ccz order i
    unfold gateTest
    rw [targetCompiledLiteralGateCheck_at R.π split tracks cap (book d) native raw i.val s (.ccz a e f) hGate]
    let src (o : Fin 3 → Bool) (d : UseDecodedRecord) (p : RegisterKeys v (cvqcPrivate17_Width lam C)) (f : TargetCCZPhysicalFreshPads v) :=
      targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit d.2.2) o) (targetCCZSelectedGateKeys operand p f)
    change (decodeNativeUse split tracks R.π (originalNativeUseAux (src (book d |>.order i.val) ((book d).ccz i.val) (padComponents _ ∘ s.live) fresh))
      (originalNativeUseKeys (src (book d |>.order i.val) ((book d).ccz i.val) (padComponents _ ∘ s.live) fresh)) _ = some ((book d).ccz i.val)) ↔ _
    rw [← hOrder d i,hD,hOld,hFresh]
  have hHGate (i : TargetHadamardIndex lam C) : ∃ q : Fin (cvqcPrivate17_Width lam C), (compiledTargetWord lam C)[i.val] = .h q := by
    cases e : (compiledTargetWord lam C)[i.val] with
    | h q => exact ⟨q,rfl⟩
    | ccz a d f => have he := i.2; rw [e] at he; contradiction
  have hCGate (i : TargetCCZIndex lam C) :
      ∃ a e f : Fin (cvqcPrivate17_Width lam C), (compiledTargetWord lam C)[i.val] = .ccz a e f := by
    cases e : (compiledTargetWord lam C)[i.val] with
    | h q => exact (i.2 (by rw [e]; rfl)).elim
    | ccz a d f => exact ⟨a,d,f,rfl⟩
  have hHRecord (i : TargetHadamardIndex lam C) : ∃ y : BellLabel, ∀ q (hGate : (compiledTargetWord lam C)[i.val] = .h q),
      decodeBell v R.π (old i.val.castSucc q) (padComponents _ (keys.hadamard i).1)
        (nativeBellRawPair (pairs := 1) (fun r => ((List.ofFn (raw (targetReadGateStart lam C i.val.val))).take cap).getD r.val false) 0) = some y := by
    obtain ⟨q,hq⟩ := hHGate i
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (hBell i q hq).2
    refine ⟨y,fun r hr => ?_⟩
    rw [RealInstr.h.inj (hr.symm.trans hq)]
    exact hy
  have hCRecord (i : TargetCCZIndex lam C) : ∃ y : UseDecodedRecord,
      ∀ a e f : Fin (cvqcPrivate17_Width lam C), ∀ hGate : (compiledTargetWord lam C)[i.val] = .ccz a e f,
        let k := targetReadGateStart lam C i.val.val
        let operand := targetCCZOperandEmbedding lam C i.val ![a,e,f] hGate
        let test (d : UseDecodedRecord) :=
          let member := orderedNativeUseMembers (useDecodedBit d.2.2)
            (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape))
          let key := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (old i.val.castSucc) (keys.ccz i))
          decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
            (targetCCZNativeRawTape v cap (fun s => (native (k+s.val)).outW.length) (fun s => raw (k+s.val))) = some d
        test y ∧ ∀ d, test d → d = y := by
    obtain ⟨a,e,f,hA⟩ := hCGate i
    let op := targetCCZOperandEmbedding lam C i.val ![a,e,f] hA
    obtain ⟨y,hy,hUnique⟩ := (hCCZRecord i op hA).2
    refine ⟨y,?_⟩
    intro a' e' f' hB
    obtain ⟨rfl,rfl,rfl⟩ := RealInstr.ccz.inj (hB.symm.trans hA)
    exact ⟨hy,hUnique⟩
  choose hd hHD using hHRecord
  choose cd hCD using hCRecord
  let d : TargetStrictGateTape lam C := (hd,cd)
  have hLocal (i : Fin n) (h : valid d i.castSucc) : gateTest d i := by
    cases hGate : (compiledTargetWord lam C)[i] with
    | h q =>
      let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
      exact (hHCheck d j q hGate h).mpr (hHD j q hGate)
    | ccz a e f =>
      let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
      exact (hCCheck d j a e f hGate h).mpr (hCD j a e f hGate).1
  have hGateMove (i : Fin n) (h : valid d i.castSucc) : valid d i.succ := by
    have hT : replay i.val = some (table i.castSucc) := hTable i.castSucc
    have hv := h
    change TargetSelectedReplayBoundary input (selected d) B.place (atPad d i.castSucc) (replay i.val) at hv
    rw [hT] at hv
    have hStep := (targetSelectedActualReplay_stage hContext hSendContext hRoots hPrepare split tracks hHadamard hHStep hCCZ hCStep
      hCmd hSend V lam C tape tr ambient first offsetBits gates reports (book d) native raw (selected d) B R hJobs hDepth state initial
      hPerm hRoster hAt hOffset hBounds hLength hGates hReports hRaw hFits (hOrder d) (fun _ _ => rfl)
      i (table i.castSucc) (hLocal i h) hv).1
    change TargetSelectedReplayBoundary input (selected d) B.place ((atPad d i.castSucc).advance i)
      (advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) (table i.castSucc)) at hStep
    rw [hMove i] at hStep
    change TargetSelectedReplayBoundary input (selected d) B.place (atPad d i.succ) (replay i.succ.val)
    rw [hTable i.succ]
    exact hStep
  have hStart : valid d 0 := by
    have hKey : padComponents (Positions v) ∘ (atPad d 0).live = initial := by
      funext q
      exact (padComponents (Positions v)).apply_symm_apply _
    refine ⟨targetInitialLiveGeometry v depth lam C,?_,fun _ _ => rfl⟩
    rw [hKey]
    exact congrArg some hSeed
  have hValid : ∀ j, valid d j := Fin.induction hStart hGateMove
  have hPass := (targetOriginalPadTapePasses_iff_at R.π split tracks (book d) (p d)
    (targetCompiledLiteralGateCheck R.π split tracks cap (book d) native raw)).mpr (fun i => hLocal i (hValid i.castSucc))
  have hGuard (d : TargetStrictGateTape lam C) :=
    targetOriginalNativeReadPadTapeEquiv_literalGuard hOut R.π split tracks cap (book d) output native msg raw hFits (p d)
  refine ⟨d,(hGuard d).mpr ⟨hPass,?_⟩,?_⟩
  · intro j
    have hKey := hKeys d (Fin.last n) (hValid (Fin.last n))
    let s := atPad d (Fin.last n)
    have hFinal : s.live = (targetOriginalPadTapeEquiv (targetCompiledGatePadCut R.π split tracks (book d)) 0 n (p d)).1 :=
      TargetGatePadState.remaining_live_final s ▸ targetGatePadStateAt_remaining_live (p d) n le_rfl
    change MeasurementBasis.z.decode v R.π
      (padComponents _ ((targetOriginalPadTapeEquiv (targetCompiledGatePadCut R.π split tracks (book d)) 0 n (p d)).1
        (targetOutputSelection lam C hOut j))) _ = some (output j)
    rw [← hFinal,show padComponents _ (s.live (targetOutputSelection lam C hOut j)) =
      old (Fin.last n) (targetOutputSelection lam C hOut j) from congrFun hKey _]
    exact (hTerminal' j).2
  · intro e hE
    have hPassE := ((hGuard e).mp hE).1
    have hValidE (j : Fin (n+1)) : valid e j :=
      (targetSelectedActualReplay_onStrictTape hContext hSendContext hRoots hPrepare split tracks hHadamard hHStep hCCZ hCStep
        hCmd hSend V lam C tape tr ambient first offsetBits gates reports (book e) native raw (selected e) B R hJobs hDepth state initial
        hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hFits (hOrder e) (fun _ _ => rfl) hPassE).1 j.val
        (Nat.le_of_lt_succ j.isLt)
    have hTests (i : Fin n) : gateTest e i := targetOriginalPadTapePasses_at R.π split tracks (book e) (p e) _ hPassE i
    apply Prod.ext
    · funext i
      obtain ⟨q,hGate⟩ := hHGate i
      exact Option.some.inj (((hHCheck e i q hGate (hValidE i.val.castSucc)).mp (hTests i.val)).symm.trans (hHD i q hGate))
    · funext i
      obtain ⟨a,f,g,hGate⟩ := hCGate i
      exact (hCD i a f g hGate).2 (e.2 i) ((hCCheck e i a f g hGate (hValidE i.val.castSucc)).mp (hTests i.val))

end QSampVerif

end


