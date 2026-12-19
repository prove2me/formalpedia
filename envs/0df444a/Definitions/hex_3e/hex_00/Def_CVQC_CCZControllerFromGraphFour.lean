-- Prove2me | Definitions.hex_3e.hex_00.Def_CVQC_CCZControllerFromGraphFour
-- name    : CVQC_CCZControllerFromGraphFour
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T05:17:01.818737+00:00
-- url     : https://prove2.me/theorems/3e0005a1-5d33-56f9-a779-8e855c7f6856
-- title:
--   CCZ Controller From Graph Four
-- statement:
--   - **CCZ Controller From Graph Four.** The actual CCZ controller of a passing graph/Four row uses the same physical roster and the same original reported keys as the chosen graph witness. The private tape used to index its Four chart can share only the suffix following original source preparation.
--
--   The corresponding formal source is [Lem_QSampVerif_ProtocolCCZControllerFromGraphFour](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZControllerFromGraphFour.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZControllerFromGraphFour.lean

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

import Definitions.hex_11.hex_d2.Def_CVQC_TargetCircuit_dfeff27f3d


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZControllerFromGraphFour


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ TrapCode
open scoped Classical

attribute [local irreducible] protocolScale Fintype.equivFin protocolPreparationJobs
  protocolPreparationFrontSetup protocolPrivatePermutation protocolPreparationRunTapes protocolCCZRecordedKeys

/-- The actual CCZ controller of a passing graph/Four row uses the
same physical roster and the same original reported keys as the
chosen graph witness. The private tape used to index its Four chart
can share only the suffix following original source preparation. -/
theorem protocolOriginalCCZController_fromGraphFour {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape reference : Str) (graph disclosed history : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cut := front.rounds x
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let done := prior.rounds x
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary reference
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let bits := protocolCoinPrecision μ
    let core := (Pprep lam C).n
    let base := (physicalBase x).length
    let keys := protocolCCZRecordedKeys S V lam C boundary tape graph p
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    tape.drop boundary = reference.drop boundary →
    graph.length = cut → (front.output (front.view x tape graph)).isSome = true →
    graph <+: disclosed → disclosed.length = cut+1 →
    disclosed <+: history → history.length = begin →
    (beforeCCZ.output (beforeCCZ.view x tape history)).isSome = true →
    done = begin+count →
    (∀ q : Transcript, q.length < done → V.next (V.view x tape q) = prior.next (prior.view x tape q)) →
    ∀ (F : FourRosterReplay v depth bits base core start (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      π (protocolPreparationJobs lam C) tapes keys),
    ∃ R : NativeCCZRun v depth core,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = count ∧
      R.orders = protocolDistillationOrderTable lam C boundary tape ∧
      F.targetAcceptedLayout.perm = flatTrapPermutation R.π ∧ F.targetAcceptedLayout.roster = R.roster ∧
      ∀ q : Transcript, history <+: q →
        let view := V.view x tape q
        let current := R.stateAt split tracks begin (V.msgBound x) q
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape q) = current.map (fun _ => []) ∧
        ∀ h : q.length-begin < R.horizon,
          V.next view =
            (current.map (R.command split tracks (q.length-begin)
              (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] := by
  intro x μ v depth cut begin count done boundary plans p start bits core base keys π tapes
    hSuffix hGraph hPass hPrefix hDisclosed hExtend hBegin hFour hDone hNext F
  have hTake (q : Transcript) (hq : graph <+: q) : q.take cut = graph := by
    obtain ⟨rest,rfl⟩ := hq
    rw [← hGraph,List.take_append_length]
  have hDisclosePass : (front.output (front.view x tape (disclosed.take cut))).isSome = true :=
    (congrArg (fun tr => (front.output (front.view x tape tr)).isSome) (hTake disclosed hPrefix)).trans hPass
  obtain ⟨R,hJobs,hHorizon,hOrders,hReplay⟩ :=
    protocolOriginalCCZController_afterFour_of_accepted hFront hCCZ hCap lam C tape disclosed history
      hDone hNext hDisclosed hDisclosePass hExtend hBegin hFour
  have hGraphPrefix := hPrefix.trans hExtend
  have hLen : cut ≤ history.length := hGraph.symm.trans_le hGraphPrefix.length_le
  have hHistoryPass : (front.output (front.view x tape (history.take cut))).isSome = true :=
    (congrArg (fun tr => (front.output (front.view x tape tr)).isSome) (hTake history hGraphPrefix)).trans hPass
  have hBank := (hReplay history (List.prefix_refl _)).1
  obtain ⟨B,hPerm,hRoster,_,_,_,hData⟩ := targetAcceptedLayout_fromFront_original
    hFront hAuth hLayout (hCap.trans hFrontCap) lam C tape history R hLen hHistoryPass hBank
  have hPlan : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix
  have hPrefixData := TargetAcceptedLayout.matchesFourData_disclosure (V := V) hFront
    lam C tape reference graph history B hGraphPrefix hGraph.symm.le hPlan hData
  have hPermEq : protocolPrivatePermutation lam C boundary tape = π :=
    (protocolPreparationPrivateData_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).1
  have hTapeEq : protocolPreparationRunTapes lam C boundary tape = tapes :=
    (protocolPreparationTapes_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).2
  let matchData (q : Equiv.Perm (Fin (3*7^v)) × List Str) := B.MatchesFourData bits base start q.1 q.2 keys
  let actual := (protocolPrivatePermutation lam C boundary tape,protocolPreparationRunTapes lam C boundary tape)
  have hActual : matchData actual := hPrefixData
  have hPair : actual = (π,tapes) := Prod.ext hPermEq hTapeEq
  have hFixed : matchData (π,tapes) := (congrArg matchData hPair).mp hActual
  have hSame : B = F.targetAcceptedLayout := B.eq_of_matchesFourData F hFixed
  refine ⟨R,hJobs,hHorizon,hOrders,?_,?_,hReplay⟩
  · exact (congrArg (fun G : TargetAcceptedLayout v depth core lam C => G.perm) hSame).symm.trans hPerm
  · exact (congrArg (fun G : TargetAcceptedLayout v depth core lam C => G.roster) hSame).symm.trans hRoster

end QSampVerif.HNTest.NativeMeasurement

end


