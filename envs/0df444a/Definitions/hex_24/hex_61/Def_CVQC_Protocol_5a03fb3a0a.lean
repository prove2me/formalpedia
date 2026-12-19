-- Prove2me | Definitions.hex_24.hex_61.Def_CVQC_Protocol_5a03fb3a0a
-- name    : CVQC_Protocol_5a03fb3a0a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:06:29.273632+00:00
-- url     : https://prove2.me/theorems/24619f7c-a43a-5b12-af00-39ab11179b88
-- title:
--   CCZ Command Path
-- statement:
--   - **CCZ Command Path.** The actual Section 10 verifier sends a certified untruncated Eval command at each earlier CCZ round of an accepted physical trajectory.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeCCZCommandPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeCCZCommandPath.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeCCZCommandPath.lean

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

import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e



set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval _root_.QSampVerif.NativeEvalProgram TriorthogonalCCZ

attribute [local irreducible] protocolScale

/-- The actual Section 10 verifier sends a certified untruncated Eval
command at each earlier CCZ round of an accepted physical trajectory. -/
theorem ProtocolCCZContinuationSpec.command_onAcceptedPrefix
    {front beforeCCZ V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover} {bank state : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ V Pprep bank state split tracks)
    (hCap : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (tr : List (Str × Str)) (k : ℕ) :
    let x := commonInput lam C
    let start := beforeCCZ.rounds x
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let core := (Pprep lam C).n
    front.rounds x ≤ start → start ≤ k → k ≤ tr.length → k-start < protocolCCZDistillationRounds lam C →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand core gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        NativeProgramEncoding.evalProgram core gates reports cmd.circuit cmd.dataFits := by
  intro x start gates reports core hClock hStart hEnd hRound hAccepted
  let cut := front.rounds x
  let past := tr.take cut
  have hCut : cut ≤ k := hClock.trans hStart
  have hLen : past.length = cut := by
    change (tr.take cut).length = cut
    rw [List.length_take,Nat.min_eq_left (hCut.trans hEnd)]
  have hFront : (front.output (front.view x tape past)).isSome = true := by
    cases h : front.output (front.view x tape past) with
    | none => rw [hRun.1 lam C tape tr h] at hAccepted; cases hAccepted
    | some s => rfl
  obtain ⟨R,_,hHorizon,_,hAt⟩ := hRun.2.1 lam C tape past hLen hFront
  obtain ⟨_,_,hOut,_⟩ := hAt tr rfl
  let pastFour := tr.take start
  let accepted := (beforeCCZ.output (beforeCCZ.view x tape pastFour)).isSome
  let current := R.stateAt split tracks start (V.msgBound x) tr
  change V.output (V.view x tape tr) = (if accepted then current.map (fun _ => []) else none) at hOut
  have hData : accepted = true ∧ current.isSome = true := by
    rw [hOut] at hAccepted
    cases ha : accepted <;> simp [ha] at hAccepted ⊢
    exact hAccepted
  have hTake : (tr.take k).take cut = past := by rw [List.take_take,Nat.min_eq_left hCut]
  have hKeep : (tr.take k).take start = pastFour := by rw [List.take_take,Nat.min_eq_left hStart]
  have hk : (tr.take k).length = k := by rw [List.length_take,Nat.min_eq_left hEnd]
  have hIndex : (tr.take k).length-start < R.horizon := by rw [hk,hHorizon]; exact hRound
  have ⟨hGates,hReports⟩ := protocolCCZStaticSlots_fit lam C
  obtain ⟨cmd,hRead,hCommand⟩ := R.acceptedPrefix_hasNativeCircuit split tracks start (V.msgBound x) k gates reports tr
    hData.2 hIndex hGates hReports
  obtain ⟨_,_,_,hNext⟩ := hAt (tr.take k) hTake
  have hSend := hNext (by rw [hk]; exact hStart) hIndex
  change V.next (V.view x tape (tr.take k)) =
    (if (beforeCCZ.output (beforeCCZ.view x tape ((tr.take k).take start))).isSome then _ else []) at hSend
  rw [hKeep,if_pos hData.1,hCommand] at hSend
  exact ⟨cmd,hRead,by rw [hSend]; exact hCap.takeProgram lam C cmd.circuit cmd.dataFits⟩

/-- One accepted Section 10 prefix certifies every Eval command from
the first four-ary node through the last CCZ decoder round. -/
theorem ProtocolCCZContinuationSpec.command_beforeTarget
    {front beforeCCZ V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover} {bank state : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ V Pprep bank state split tracks)
    (hCap : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (tr : List (Str × Str)) (k : ℕ) :
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let core := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    front.rounds x+1 ≤ k → k < start+protocolCCZDistillationRounds lam C →
    start ≤ tr.length → k ≤ tr.length → (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand core gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        NativeProgramEncoding.evalProgram core gates reports cmd.circuit cmd.dataFits := by
  intro x gates reports core start hFirst hK hFull hLen hAccepted
  obtain ⟨hReject,hRuns,hFour,hClock,hNext,hMessage⟩ := hRun
  have hStart : start = front.rounds x+1+protocolFourAndGadgetRounds lam C := hClock lam C
  by_cases hEarly : k < start
  · let cut := front.rounds x
    let past := tr.take cut
    let middle := tr.take start
    have hPast : past.length = cut := by
      change (tr.take cut).length = cut
      rw [List.length_take,Nat.min_eq_left (by omega)]
    have hFront : (front.output (front.view x tape past)).isSome = true := by
      cases h : front.output (front.view x tape past) with
      | none => rw [hReject lam C tape tr h] at hAccepted; cases hAccepted
      | some s => rfl
    obtain ⟨R,_,_,_,hAt⟩ := hRuns lam C tape past hPast hFront
    obtain ⟨_,_,hOut,_⟩ := hAt tr rfl
    have hMiddle : (beforeCCZ.output (beforeCCZ.view x tape middle)).isSome = true := by
      cases h : beforeCCZ.output (beforeCCZ.view x tape middle) with
      | none =>
        change V.output (V.view x tape tr) = (if (beforeCCZ.output (beforeCCZ.view x tape middle)).isSome then _ else none) at hOut
        rw [hOut,h] at hAccepted
        cases hAccepted
      | some s => rfl
    have hMiddleLen : middle.length = start := by
      change (tr.take start).length = start
      rw [List.length_take,Nat.min_eq_left hFull]
    obtain ⟨cmd,hRead,hCmd⟩ := hFour lam C tape middle k hFirst hEarly (by rw [hMiddleLen]; omega) hMiddle
    have hBefore : (tr.take k).length < beforeCCZ.rounds x := by
      rw [List.length_take,Nat.min_eq_left hLen]
      exact hEarly
    have hTake : middle.take k = tr.take k := by
      change (tr.take start).take k = _
      rw [List.take_take,Nat.min_eq_left hEarly.le]
    rw [hTake] at hCmd
    exact ⟨cmd,hRead,by rw [hNext x tape (tr.take k) hBefore,hMessage]; exact hCmd⟩
  · have hEarlier : front.rounds x ≤ start := by omega
    have hStartK : start ≤ k := Nat.le_of_not_gt hEarly
    have hRound : k-start < protocolCCZDistillationRounds lam C := by omega
    exact ProtocolCCZContinuationSpec.command_onAcceptedPrefix ⟨hReject,hRuns,hFour,hClock,hNext,hMessage⟩
      hCap lam C tape tr k hEarlier hStartK hLen hRound hAccepted

/-- Any accepted target continuation with certified post-CCZ commands
inherits certified earlier commands from the literal Section 10 prefix. -/
theorem ProtocolCCZContinuationSpec.appendTargetCommands
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover} {bank state : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank state split tracks)
    (hCap : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) :
    let x := commonInput lam C
    let core := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cut := prior.rounds x
    cut = front.rounds x+1+protocolThroughCCZRounds lam C → cut ≤ V.rounds x →
    V.msgBound = prior.msgBound →
    (∀ tape tr, tr.length < cut → V.next (V.view x tape tr) = prior.next (prior.view x tape tr)) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take cut))).isSome = true) →
    (∀ tape (tr : List (Str × Str)) k, tr.length = V.rounds x → cut ≤ k → k < tr.length →
      (V.output (V.view x tape tr)).isSome = true →
      ∃ cmd : SharedEvalCommand core gates, cmd.circuit.outW.length ≤ reports ∧
        (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
          NativeProgramEncoding.evalProgram core gates reports cmd.circuit cmd.dataFits) →
    ProtocolEvalCommandSpec V lam C (front.rounds x+1) core gates reports := by
  intro x core gates reports cut hCut hHorizon hMsg hNext hPass hTarget tape tr k common hLen hFirst hK hAccepted
  change tr.length = V.rounds x at hLen
  by_cases h : k < cut
  · let past := tr.take cut
    have hPast : past.length = cut := by
      change (tr.take cut).length = cut
      rw [List.length_take,Nat.min_eq_left (hHorizon.trans_eq hLen.symm)]
    have hClock : beforeCCZ.rounds x+protocolCCZDistillationRounds lam C = cut := by
      have hBefore : beforeCCZ.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
      rw [hBefore,hCut,protocolThroughCCZRounds]
      omega
    have hFull : beforeCCZ.rounds x ≤ past.length := by rw [hPast,← hClock]; exact Nat.le_add_right ..
    have hPastK : k ≤ past.length := by rw [hPast]; exact h.le
    have hRound : k < beforeCCZ.rounds x+protocolCCZDistillationRounds lam C := by rwa [hClock]
    have hCapPrior : ProtocolSharedEvalFits prior Pprep := by
      unfold ProtocolSharedEvalFits at hCap ⊢
      rwa [hMsg] at hCap
    obtain ⟨cmd,hRead,hAt⟩ := hRun.command_beforeTarget hCapPrior lam C tape past k hFirst hRound hFull hPastK (hPass tape tr hAccepted)
    have hBeforeK : (tr.take k).length < cut := by rw [List.length_take,Nat.min_eq_left hK.le]; exact h
    have hTake : past.take k = tr.take k := by
      change (tr.take cut).take k = _
      rw [List.take_take,Nat.min_eq_left h.le]
    rw [hTake] at hAt
    exact ⟨cmd,hRead,by rw [hNext tape (tr.take k) hBeforeK,hMsg]; exact hAt⟩
  · exact hTarget tape tr k hLen (Nat.le_of_not_gt h) hK hAccepted

end QSampVerif.HNTest.NativeMeasurement


