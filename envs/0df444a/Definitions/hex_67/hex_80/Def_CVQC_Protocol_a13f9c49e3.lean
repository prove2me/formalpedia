-- Prove2me | Definitions.hex_67.hex_80.Def_CVQC_Protocol_a13f9c49e3
-- name    : CVQC_Protocol_a13f9c49e3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:31:27.321676+00:00
-- url     : https://prove2.me/theorems/67809446-268b-516d-a375-372bcc86c709
-- title:
--   Post Bell Suffix
-- statement:
--   - **Post Bell Suffix.** Replace a completed, accepted source prefix by another accepted source prefix with the same chronological retained labels and later private coins. All accepted output and all commands leading to it are preserved from the round after the original Bell report.
--   - **Synthetic Post Bell.** From the original accepted Bell report onward, the exact verifier commands and output are computable from the copied retained labels, independent source advice, and the genuine later private tape and replies. The hypothesis on the original prefix retains its actual score decision.
--   - **Grouped Source Effect.** The clipped original RSP verifier log after all source attempts.
--   - **Synthetic Post Bell Compiler.** A real post-Bell verifier callback is polynomial time on the opened retained labels, private later tape, and chronological later records. Independent advice supplies the encrypted history needed internally by the original verifier.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolPostBellSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPostBellSuffix.lean), [Lem_QSampVerif_ProtocolSyntheticPostBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSyntheticPostBell.lean), [Lem_QSampVerif_ProtocolGroupedSourceEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGroupedSourceEffect.lean), [Lem_QSampVerif_ProtocolSyntheticPostBellCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSyntheticPostBellCompiler.lean), [Lem_QSampVerif_ProtocolSyntheticResidualTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSyntheticResidualTail.lean), [Lem_QSampVerif_ProtocolPreparedBinaryGadget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedBinaryGadget.lean), [Lem_QSampVerif_ProtocolSourceAttemptGrouping](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSourceAttemptGrouping.lean), [Lem_QSampVerif_ProtocolNativeSourceGroupedWindows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSourceGroupedWindows.lean), [Lem_QSampVerif_ProtocolNativeGroupedReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGroupedReadout.lean), [Lem_QSampVerif_ProtocolOriginalMarkedMoment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalMarkedMoment.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPostBellSuffix.lean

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

import Definitions.hex_87.hex_dc.Def_CVQC_Protocol_a3f3750ec1
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_aa.hex_1b.Def_CVQC_StatePreparation_e7f53342f9
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_ba.hex_0f.Def_CVQC_Protocol_e311dedc00
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_cb.hex_f8.Def_CVQC_StatePreparation_71260a9ae4
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_88.hex_a9.Def_CVQC_Protocol_cea349c3b0
import Definitions.hex_1f.hex_9a.Def_CVQC_StatePreparation_9523ccd997
import Definitions.hex_4c.hex_ac.Def_CVQC_Protocol_b36030d4de
import Definitions.hex_ec.hex_b3.Def_CVQC_StatePreparation_3da0c09852
import Definitions.hex_16.hex_89.Def_CVQC_StatePreparation_144f7f97ee
import Definitions.hex_35.hex_dc.Def_CVQC_StatePreparation_7fbf1ecb05


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPostBellSuffix


set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
attribute [local irreducible] protocolScale

/-- Replace a completed, accepted source prefix by another accepted source
prefix with the same chronological retained labels and later private coins.
All accepted output and all commands leading to it are preserved from the
round after the original Bell report. -/
def ProtocolPostBellSuffixCallbacksUsing {A : Type} (labels : RSPAttemptLog → A) (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript),
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let raw (tr : Transcript) := tr.map fun row => row.2.take (V.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    let after := V.rounds x-start
    left.length = start → right.length = start →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    labels (log leftTape left) = labels (log rightTape right) →
    (∀ (_ : NeZero p.side),
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw left) = true ∧
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw right) = true) →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++replayTail omitOutgoing tail))) ∧
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++replayTail omitOutgoing tail)))

/-- Post-Bell pairing on equal complete retained private labels. -/
abbrev ProtocolPostBellSuffixCallbacksWith (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ProtocolPostBellSuffixCallbacksUsing RSPAttemptLog.retainedLabels S b V suffix offset family omitOutgoing

/-- Post-Bell pairing on equal computation labels and independent tag labels. -/
abbrev ProtocolPostBellComputationSuffixCallbacksWith (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ProtocolPostBellSuffixCallbacksUsing RSPAttemptLog.computationLabels S b V suffix offset family omitOutgoing

/-- The usual pairing carries every later transcript record. -/
def ProtocolPostBellSuffixCallbacks (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ProtocolPostBellSuffixCallbacksWith S b V suffix offset family false

theorem protocolPostBellSuffixCallbacksUsing_of_pair
    {A : Type} (labels : RSPAttemptLog → A)
    (hProject : ∀ left right, labels left = labels right → left.computationLabels = right.computationLabels)
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    {omitOutgoing : Bool}
    (hPrepared : ProtocolPreparedSuffixCallbacksUsing labels S b front V suffix offset family omitOutgoing)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPostBellSuffixCallbacksUsing labels S b V suffix offset family omitOutgoing := by
  intro lam C leftTape rightTape left right x plans p N sourceBits start raw log after
    hLeft hRight hTape hLog hAccept
  have hComp := hProject (log leftTape left) (log rightTape right) hLog
  let pre := front.rounds x
  let cut := pre+1
  let middle := beforeCCZ.rounds x
  let target := prior.rounds x
  let finish := V.rounds x
  have hStart : start ≤ pre := by
    have he := (hFront lam C leftTape).2.2.2.2.2.2.1
    change pre = start+mbqcPlanEdgeRounds plans+_ at he
    omega
  have hMiddle : middle = cut+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
  have hTarget : target = cut+protocolThroughCCZRounds lam C := (hClocks lam C).1
  have hFinish : finish = cut+protocolThroughTargetRounds lam C := (hClocks lam C).2
  have hCut : cut ≤ finish := by omega
  have hPreTarget : pre ≤ target := by omega
  have hPreMiddle : pre < middle := by omega
  have hMidTarget : middle ≤ target := by rw [hMiddle,hTarget,protocolThroughCCZRounds]; omega
  have hBoundary : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C leftTape
  have hLater : leftTape.drop (offset x).length = rightTape.drop (offset x).length := by
    have he := congrArg (List.drop ((offset x).length-sourceBits)) hTape
    simpa only [List.drop_drop,show sourceBits+((offset x).length-sourceBits) = (offset x).length by omega] using he
  obtain ⟨_,_,hReveal,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C (offset x).length (offset x).length
    leftTape rightTape le_rfl hLater
  have hReplay (tail : Transcript) :=
    hFront.paired_postBell_replay_computationLabels lam C leftTape rightTape left right tail omitOutgoing hLeft hRight hBoundary hTape
      (by simpa only [← hFrontMsg] using hComp) (by simpa only [← hFrontMsg] using hAccept)
  have hTake (base tail : Transcript) (hBase : base.length = start) (j : ℕ) (hj : start ≤ j) :
      (base++tail).take j = base++tail.take (j-start) := by
    rw [List.take_append,List.take_of_length_le (hBase.symm ▸ hj),hBase]
  have hHead (base tail : Transcript) (hBase : base.length = start) :
      (base++tail).take start = base := by rw [← hBase,List.take_append_length]
  have hLen (tail : Transcript) : (left++tail).length = start+tail.length := by simp only [List.length_append,hLeft]
  have hLenR (tail : Transcript) : (right++replayTail omitOutgoing tail).length = (left++tail).length := by
    simp only [List.length_append,hLeft,hRight,replayTail_length]
  have hRaw (W : ClassicalVerifier) (tail : Transcript) (j : ℕ) (hj : start ≤ j) :
      ((left++tail).getD j ([],[])).2.take (W.msgBound x) = ((right++replayTail omitOutgoing tail).getD j ([],[])).2.take (W.msgBound x) := by
    rw [show ((left++tail).getD j ([],[])).2 = (tail.getD (j-start) ([],[])).2 by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (hLeft.symm ▸ hj),hLeft],
      show ((right++replayTail omitOutgoing tail).getD j ([],[])).2 =
        ((replayTail omitOutgoing tail).getD (j-start) ([],[])).2 by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (hRight.symm ▸ hj),hRight],replayTail_snd_getD]
  let leftPass (tail : Transcript) := (front.output (front.view x leftTape ((left++tail).take pre))).isSome
  let rightPass (tail : Transcript) := (front.output (front.view x rightTape ((right++replayTail omitOutgoing tail).take pre))).isSome
  have hPassEq (tail : Transcript) (h : pre ≤ (left++tail).length) : leftPass tail = rightPass tail :=
    congrArg Option.isSome ((hReplay tail).2 h).1
  have hReject (tape : Str) (tr : Transcript)
      (hh : (front.output (front.view x tape (tr.take pre))).isSome = false) : V.output (V.view x tape tr) = none := by
    cases hOutput : V.output (V.view x tape tr) with
    | none => rfl
    | some w =>
      have hLive := hAcceptPrior lam C tape tr (by rw [hOutput]; rfl)
      have hNone : front.output (front.view x tape (tr.take pre)) = none := by
        cases hs : front.output (front.view x tape (tr.take pre)) <;> simp_all only [Option.isSome_some,Bool.true_eq_false]
      have hStop := hRun.1 lam C tape (tr.take target)
      change front.output (front.view x tape ((tr.take target).take pre)) = none →
        prior.output (prior.view x tape (tr.take target)) = none at hStop
      rw [List.take_take,Nat.min_eq_left hPreTarget] at hStop
      change (prior.output (prior.view x tape (tr.take target))).isSome = true at hLive
      rw [hStop hNone] at hLive
      cases hLive
  let rest (tail : Transcript) := tail.drop (cut-start)
  let leftCut (tail : Transcript) := left++tail.take (cut-start)
  let rightCut (tail : Transcript) := right++replayTail omitOutgoing (tail.take (cut-start))
  have hLeftJoin (tail : Transcript) : leftCut tail++rest tail = left++tail := by
    dsimp only [leftCut,rest]
    rw [List.append_assoc,List.take_append_drop]
  have hRightJoin (tail : Transcript) : rightCut tail++replayTail omitOutgoing (rest tail) = right++replayTail omitOutgoing tail := by
    dsimp only [rightCut,rest]
    rw [List.append_assoc,← replayTail_append,List.take_append_drop]
  have hLate (tail : Transcript) (hl : cut ≤ (left++tail).length) (hp : leftPass tail = true) :
      (∀ t : Transcript, t.length = finish-cut →
        V.output (V.view x leftTape (leftCut tail++t)) = V.output (V.view x rightTape (rightCut tail++replayTail omitOutgoing t))) ∧
      (∀ t : Transcript, t.length < finish-cut →
        (∃ extra : Transcript, (t++extra).length = finish-cut ∧ (V.output (V.view x leftTape (leftCut tail++t++extra))).isSome = true) →
        V.next (V.view x leftTape (leftCut tail++t)) = V.next (V.view x rightTape (rightCut tail++replayTail omitOutgoing t))) := by
    have hTail : cut-start ≤ tail.length := by rw [hLen] at hl; omega
    have hLC : (leftCut tail).length = cut := by
      simp only [leftCut,hLen,List.length_take,Nat.min_eq_left hTail]
      omega
    have hRC : (rightCut tail).length = cut := (hLenR _).trans hLC
    have hCutTake (base extra : Transcript) (hb : base.length = start) :
        (base++extra.take (cut-start)).take pre = (base++extra).take pre := by
      rw [hTake base _ hb pre hStart,hTake base _ hb pre hStart,List.take_take,Nat.min_eq_left (by omega)]
    have hLCpass : (front.output (front.view x leftTape ((leftCut tail).take pre))).isSome = true := by
      dsimp only [leftCut]
      rw [hCutTake left tail hLeft]
      exact hp
    have hRCpass : (front.output (front.view x rightTape ((rightCut tail).take pre))).isSome = true := by
      dsimp only [rightCut]
      rw [← replayTail_take,hCutTake right (replayTail omitOutgoing tail) hRight]
      exact (hPassEq tail (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hl))).symm.trans hp
    exact hPrepared lam C leftTape rightTape (leftCut tail) (rightCut tail) hLC hRC hLCpass hRCpass hTape
      (by
        change labels (log leftTape ((left++tail.take (cut-start)).take start)) =
          labels (log rightTape ((right++replayTail omitOutgoing (tail.take (cut-start))).take start))
        rw [hHead left _ hLeft,hHead right _ hRight]
        exact hLog) (hRaw V _)
  constructor
  · intro tail ht
    have hFull : (left++tail).length = finish := by rw [hLen,ht]; change start+(finish-start)=finish; omega
    have hl : cut ≤ (left++tail).length := hCut.trans_eq hFull.symm
    cases hp : leftPass tail
    · have hr := (hPassEq tail ((Nat.le_succ pre).trans hl)).symm.trans hp
      exact (hReject leftTape (left++tail) hp).trans (hReject rightTape (right++replayTail omitOutgoing tail) hr).symm
    · have hs : (rest tail).length = finish-cut := by
        dsimp only [rest]
        rw [List.length_drop,ht]
        change (finish-start)-(cut-start)=finish-cut
        omega
      have he := (hLate tail hl hp).1 (rest tail) hs
      rwa [hLeftJoin,hRightJoin] at he
  · intro tail ht ⟨extra,hTotal,hPass⟩
    let full := tail++extra
    have hFull : (left++full).length = finish := by
      rw [hLen,show full.length = after from hTotal]
      change start+(finish-start)=finish
      omega
    have hSome : leftPass full = true := by
      cases hx : leftPass full
      · have hStop := hReject leftTape (left++full) hx
        change V.output (V.view x leftTape (left++(tail++extra))) = none at hStop
        rw [← List.append_assoc] at hStop
        rw [hStop] at hPass
        cases hPass
      · rfl
    by_cases hBefore : (left++tail).length < pre
    · have hKeep := ((hReplay full).2 ((Nat.le_succ pre).trans (hCut.trans_eq hFull.symm))).2 hSome
      rw [hNextFront lam C leftTape _ hBefore,hNextFront lam C rightTape _ ((hLenR _).trans_lt hBefore)]
      exact (hReplay tail).1 hKeep hBefore
    have hLength : pre ≤ (left++tail).length := Nat.le_of_not_gt hBefore
    have hPrepTake (base : Transcript) (hBase : base.length = start) :
        (base++full).take pre = (base++tail).take pre := by
      dsimp only [full]
      rw [← List.append_assoc,List.take_append]
      have hl : (base++tail).length = (left++tail).length := by simp only [List.length_append,hBase,hLeft]
      rw [Nat.sub_eq_zero_of_le (hLength.trans_eq hl.symm),List.take_zero,List.append_nil]
    have hp : leftPass tail = true := by
      unfold leftPass at hSome ⊢
      rwa [hPrepTake left hLeft] at hSome
    have hr : rightPass tail = true := (hPassEq tail hLength).symm.trans hp
    by_cases hh : (left++tail).length = pre
    · have hLeftMid : (left++tail).length < middle := hh.trans_lt hPreMiddle
      rw [hNextPrior lam C leftTape _ (hLeftMid.trans_le hMidTarget),
        hNextPrior lam C rightTape _ ((hLenR _).trans_lt (hLeftMid.trans_le hMidTarget)),
        hRun.2.2.2.2.1 x leftTape _ hLeftMid,hRun.2.2.2.2.1 x rightTape _ ((hLenR _).trans_lt hLeftMid)]
      let W := beforeCCZ
      have hW : W.msgBound = front.msgBound := hRun.2.2.2.2.2.symm.trans (hMsg.symm.trans hFrontMsg)
      apply (hFour lam C leftTape rightTape (left++tail) (right++replayTail omitOutgoing tail) hLength (hLenR _).symm ⟨hReveal,hOrder⟩
        (hp.trans hr.symm) ?_ (fun j hj => hRaw W _ j (by change pre+1 ≤ j at hj; omega))).1
      intro _
      obtain ⟨hGeo,hBase,hFit⟩ := hLayout lam C
      let base := (physicalBase x).length
      let ambient := (Pprep lam C).n
      obtain ⟨_,hBank⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hW lam C leftTape (left++tail) base ambient
        hGeo hBase (hFit leftTape) hLength hp
      have hBankEq := protocolCCZBank_eq_of_computationLabels hFront hAuth hW lam C leftTape rightTape
        (left++tail) (right++replayTail omitOutgoing tail) base ambient hGeo hBase (hFit leftTape) hLength (hLength.trans_eq (hLenR _).symm)
        hp hr hBoundary hTape (by
          change (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
            (sourceFirstDecoder p.evalCode) leftTape (((left++tail).take start).map fun row => row.2.take (W.msgBound x))).computationLabels =
            (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
            (sourceFirstDecoder p.evalCode) rightTape (((right++replayTail omitOutgoing tail).take start).map fun row => row.2.take (W.msgBound x))).computationLabels
          rw [hHead left tail hLeft,hHead right (replayTail omitOutgoing tail) hRight,hW,← hFrontMsg]
          exact hComp) (fun j hj => congrArg (fun w : Str => w.getD 0 false) (hRaw W _ j hj))
      refine ⟨_,_,?_,hBank,hBankEq.symm.trans hBank⟩
      simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
    have hl : cut ≤ (left++tail).length := by omega
    have hTail : cut-start ≤ tail.length := by rw [hLen] at hl; omega
    have hRemaining : (rest tail).length < finish-cut := by
      dsimp only [rest]
      rw [List.length_drop]
      change tail.length < finish-start at ht
      omega
    have hRemainingFull : (rest tail++extra).length = finish-cut := by
      dsimp only [rest]
      rw [List.length_append,List.length_drop]
      have hh : tail.length+extra.length = finish-start := by simpa only [List.length_append] using hTotal
      omega
    have he := (hLate tail hl hp).2 (rest tail) hRemaining ⟨extra,hRemainingFull,by rwa [hLeftJoin]⟩
    rwa [hLeftJoin,hRightJoin] at he

theorem protocolPostBellSuffixCallbacksWith_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    {omitOutgoing : Bool}
    (hPrepared : ProtocolPreparedLabelSuffixCallbacksWith S b front V suffix offset family omitOutgoing)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPostBellSuffixCallbacksWith S b V suffix offset family omitOutgoing :=
  protocolPostBellSuffixCallbacksUsing_of_pair RSPAttemptLog.retainedLabels rspComputationLabels_eq_of_retainedLabels
    hFront hAuth hLayout hRun hFour hPrepared hMsg hFrontMsg hClocks hNextPrior hNextFront hAcceptPrior

theorem protocolPostBellComputationSuffixCallbacksWith_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    {omitOutgoing : Bool}
    (hPrepared : ProtocolPreparedComputationSuffixCallbacksWith S b front V suffix offset family omitOutgoing)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPostBellComputationSuffixCallbacksWith S b V suffix offset family omitOutgoing :=
  protocolPostBellSuffixCallbacksUsing_of_pair RSPAttemptLog.computationLabels (fun _ _ h => h)
    hFront hAuth hLayout hRun hFour hPrepared hMsg hFrontMsg hClocks hNextPrior hNextFront hAcceptPrior

theorem protocolPostBellSuffixCallbacks_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hPrepared : ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPostBellSuffixCallbacks S b V suffix offset family :=
  protocolPostBellSuffixCallbacksWith_of_pair hFront hAuth hLayout hRun hFour hPrepared hMsg hFrontMsg
    hClocks hNextPrior hNextFront hAcceptPrior

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSyntheticPostBell


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
attribute [local irreducible] protocolScale

private theorem cvqcPrivate2_tag_of_accepted_source (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hPass : rspVerifierAccepted S κ L bits C₀ d r modes decode tape raw = true) :
    rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw)
      (raw.getD (2*rspAttemptCount C₀ modes.length d) []) = true := by
  unfold rspVerifierAccepted at hPass
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hPass
  rw [← rspVerifierPrefixLog_takeBeforeTag S κ L bits C₀ d modes decode tape raw (rspAttemptCount C₀ modes.length d)
    hPass.1.1.le]
  exact hPass.2

/-- From the original accepted Bell report onward, the exact verifier
commands and output are computable from the copied retained labels,
independent source advice, and the genuine later private tape and replies.
The hypothesis on the original prefix retains its actual score decision. -/
theorem ProtocolPostBellSuffixCallbacksWith.synthetic_view_eq {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {omitOutgoing : Bool}
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family omitOutgoing) (lam : ℕ) (C : TargetCircuit)
    (originalTape : Str) (original : Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let cap := V.msgBound x
    let raw := original.map (fun row => row.2.take cap)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) originalTape raw
    let bell := raw.getD (2*N) []
    let after := V.rounds x-start
    ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
      (axes : Fin p.modes.length → Fin 9 → Axis) (labels : Fin p.modes.length → Qubits 9),
      p.evalCode = sourceCircuit.code → original.length = start → p.modes.length ≤ N →
      rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
      (∀ i : Fin p.modes.length, ∃ θ : Fin 4, p.modes[i].axis θ = axes i 0) →
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) →
      (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) originalTape raw = true) →
      let later := originalTape.drop sourceBits
      let rows := A.attemptRows (N := N) seed p.modes axes labels
      let view (tail : Transcript) := rspSyntheticView x later rows bell
        (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))
      (∀ tail : Transcript, tail.length = after → V.output (V.view x originalTape (original++tail)) = V.output (view tail)) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
        V.next (V.view x originalTape (original++tail)) = V.next (view tail)) := by
  intro x plans p N sourceBits start cap raw log bell after A seed axes labels hCode hOriginal hK hSeed hMode hLabels hSource later rows view
  let tape := rows.flatMap Prod.fst++later
  let hist := rspSyntheticPrefix rows bell
  let nextRaw := hist.map (fun row => row.2.take cap)
  let newLog := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape nextRaw
  let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  have hBell : bell.length ≤ cap := by
    unfold bell raw
    rw [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ht : original[2*N]? with
    | none => exact Nat.zero_le _
    | some row => exact (List.length_take_le _ _)
  obtain ⟨hHist,hTape,hRows,hLabelsNew,hNew⟩ := A.syntheticPrefix_exact (C₀ := p.calibration) (d := p.defect) (r := p.side) seed p.modes axes labels later bell hK hSeed hMode hBell
  have hCong : log.retainedLabels = newLog.retainedLabels := by
    change log.retainedLabels = (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape nextRaw).retainedLabels
    rw [hCode]
    exact hLabels.trans hLabelsNew.symm
  have hNewPass (side : NeZero p.side) : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape nextRaw = true := by
    let _ := side
    have hTag : rspTagReplyAccepted p.side log bell = true :=
      cvqcPrivate2_tag_of_accepted_source S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) originalTape raw (hSource side)
    have hTagNew : rspTagReplyAccepted p.side newLog bell = true :=
      (rspTagReplyAccepted_eq_of_retainedLabels p.side log newLog bell hCong).symm.trans hTag
    have hEquiv : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape nextRaw = rspTagReplyAccepted p.side newLog bell := by
      change rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape nextRaw = rspTagReplyAccepted p.side
          (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape nextRaw) bell
      rw [hCode]
      exact hNew
    exact hEquiv.trans hTagNew
  have hReplay := hSuffix lam C originalTape tape original hist hOriginal hHist hTape.symm hCong
    (fun side => ⟨hSource side,hNewPass side⟩)
  have hView (tail : Transcript) : view tail = V.view x tape (hist++replayTail omitOutgoing tail) :=
    rspSyntheticView_eq_view V x later rows bell (replayTail omitOutgoing tail) hRows hBell
  exact ⟨fun tail h => (hReplay.1 tail h).trans (congrArg V.output (hView tail)).symm,
    fun tail h live => (hReplay.2 tail h live).trans (congrArg V.next (hView tail)).symm⟩


/-- Use a single fixed synthetic prefix for all accepted original tag arrays
with the same retained computation labels. Its untested tags preserve the
actual Bell report and leave the exact later decrypted commands and output. -/
theorem ProtocolPostBellComputationSuffixCallbacksWith.synthetic_untested_view_eq {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {omitOutgoing : Bool}
    (hSuffix : ProtocolPostBellComputationSuffixCallbacksWith S b V suffix offset family omitOutgoing) (lam : ℕ) (C : TargetCircuit)
    (originalTape : Str) (original : Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let cap := V.msgBound x
    let raw := original.map (fun row => row.2.take cap)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) originalTape raw
    let bell := raw.getD (2*N) []
    let after := V.rounds x-start
    ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
      (axes : Fin p.modes.length → Fin 9 → Axis) (labels : Fin p.modes.length → Qubits 9),
      p.evalCode = sourceCircuit.code → original.length = start → p.modes.length ≤ N →
      rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
      (∀ i : Fin p.modes.length, ∃ θ : Fin 4, p.modes[i].axis θ = axes i 0) →
      log.computationLabels = List.ofFn (fun i => rspComputationLabel ⟨0,axes i,labels i⟩) →
      (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) originalTape raw = true) →
      let later := originalTape.drop sourceBits
      let refAxes (i : Fin p.modes.length) : Fin 9 → Axis := Fin.cons (axes i 0) (fun _ => F)
      let refLabels (i : Fin p.modes.length) : Qubits 9 := Fin.cons (labels i 0) (fun _ => false)
      let rows := A.attemptRows (N := N) seed p.modes refAxes refLabels
      let view (tail : Transcript) := rspSyntheticView x later rows bell
        (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))
      (∀ tail : Transcript, tail.length = after → V.output (V.view x originalTape (original++tail)) = V.output (view tail)) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
        V.next (V.view x originalTape (original++tail)) = V.next (view tail)) := by
  intro x plans p N sourceBits start cap raw log bell after A seed axes labels hCode hOriginal hK hSeed hMode hLabels hSource later refAxes refLabels rows view
  let tape := rows.flatMap Prod.fst++later
  let hist := rspSyntheticPrefix rows bell
  let nextRaw := hist.map (fun row => row.2.take cap)
  let newLog := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape nextRaw
  let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  have hBell : bell.length ≤ cap := by
    unfold bell raw
    rw [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ht : original[2*N]? with
    | none => exact Nat.zero_le _
    | some row => exact (List.length_take_le _ _)
  have hRefMode (i : Fin p.modes.length) : ∃ θ : Fin 4, p.modes[i].axis θ = refAxes i 0 := hMode i
  obtain ⟨hHist,hTape,hRows,hLabelsNew,hNew⟩ := A.syntheticPrefix_exact (C₀ := p.calibration) (d := p.defect) (r := p.side)
    seed p.modes refAxes refLabels later bell hK hSeed hRefMode hBell
  have hPrivate : newLog.retainedLabels = List.ofFn (fun i => (refAxes i,refLabels i)) := by
    change (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape nextRaw).retainedLabels = _
    rw [hCode]
    exact hLabelsNew
  have hCong : log.computationLabels = newLog.computationLabels := by
    rw [hLabels]
    have hSame := congrArg (List.map fun row : (Fin 9 → Axis) × Qubits 9 => rspComputationLabel ⟨0,row.1,row.2⟩) hPrivate
    calc
      _ = List.ofFn (fun i => rspComputationLabel ⟨0,refAxes i,refLabels i⟩) := by
        apply congrArg List.ofFn
        funext i
        rfl
      _ = newLog.retained.reverse.map (fun row => rspComputationLabel ⟨0,row.axes,row.label⟩) := by
        simpa only [RSPAttemptLog.retainedLabels, List.map_map, List.map_ofFn, Function.comp_def] using hSame.symm
      _ = _ := List.map_congr_left (fun row _ => rfl)
  have hSamePrivate : newLog.withUntestedTags.retainedLabels = newLog.retainedLabels := by
    rw [RSPAttemptLog.withUntestedTags_retainedLabels, hPrivate, List.map_ofFn]
    simp only [Function.comp_def, refAxes, refLabels, Fin.cons_zero]
  have hKeep := congrArg List.length hPrivate
  simp only [RSPAttemptLog.retainedLabels, List.length_map, List.length_reverse, List.length_ofFn] at hKeep
  have hValid : p.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  have hSites : p.side*p.side ≤ newLog.retained.length := by
    rw [hKeep]
    exact hValid.2.2.2.2.symm.le
  have hNewPass (side : NeZero p.side) : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape nextRaw = true := by
    let _ := side
    have hTag : rspTagReplyAccepted p.side log bell = true :=
      cvqcPrivate2_tag_of_accepted_source S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) originalTape raw (hSource side)
    have hWidth : 8*p.side^2 ≤ bell.length := by
      simp only [rspTagReplyAccepted, Bool.and_eq_true, decide_eq_true_eq] at hTag
      exact hTag.1
    have hTagNew : rspTagReplyAccepted p.side newLog bell = true :=
      (rspTagReplyAccepted_eq_of_retainedLabels p.side newLog.withUntestedTags newLog bell hSamePrivate).symm.trans
        (newLog.withUntestedTags_bell p.side hSites bell hWidth)
    have hEquiv : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape nextRaw = rspTagReplyAccepted p.side newLog bell := by
      change rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape nextRaw = rspTagReplyAccepted p.side
          (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape nextRaw) bell
      rw [hCode]
      exact hNew
    exact hEquiv.trans hTagNew
  have hReplay := hSuffix lam C originalTape tape original hist hOriginal hHist hTape.symm hCong
    (fun side => ⟨hSource side,hNewPass side⟩)
  have hView (tail : Transcript) : view tail = V.view x tape (hist++replayTail omitOutgoing tail) :=
    rspSyntheticView_eq_view V x later rows bell (replayTail omitOutgoing tail) hRows hBell
  exact ⟨fun tail h => (hReplay.1 tail h).trans (congrArg V.output (hView tail)).symm,
    fun tail h live => (hReplay.2 tail h live).trans (congrArg V.next (hView tail)).symm⟩
/-- The same synthetic replay on complete later transcript records. -/
theorem ProtocolPostBellSuffixCallbacks.synthetic_view_eq {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hSuffix : ProtocolPostBellSuffixCallbacks S b V suffix offset family) (lam : ℕ) (C : TargetCircuit)
    (originalTape : Str) (original : Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let cap := V.msgBound x
    let raw := original.map (fun row => row.2.take cap)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) originalTape raw
    let bell := raw.getD (2*N) []
    let after := V.rounds x-start
    ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
      (axes : Fin p.modes.length → Fin 9 → Axis) (labels : Fin p.modes.length → Qubits 9),
      p.evalCode = sourceCircuit.code → original.length = start → p.modes.length ≤ N →
      rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
      (∀ i : Fin p.modes.length, ∃ θ : Fin 4, p.modes[i].axis θ = axes i 0) →
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) →
      (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) originalTape raw = true) →
      let later := originalTape.drop sourceBits
      let rows := A.attemptRows (N := N) seed p.modes axes labels
      let view (tail : Transcript) := rspSyntheticView x later rows bell
        (tup (tail.flatMap fun row => [row.1.take cap,row.2.take cap]))
      (∀ tail : Transcript, tail.length = after → V.output (V.view x originalTape (original++tail)) = V.output (view tail)) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
        V.next (V.view x originalTape (original++tail)) = V.next (view tail)) :=
  ProtocolPostBellSuffixCallbacksWith.synthetic_view_eq (omitOutgoing := false) hSuffix lam C originalTape original

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The clipped original RSP verifier log after all source attempts. -/
def protocolSourceLogOf (S : QFHEScheme) (p : RSPPublicSetup) (cap : ℕ)
    (tape : Str) (history : Transcript) : RSPAttemptLog :=
  rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode)
    tape (history.map fun row => row.2.take cap)

/-- An original history realizing one grouped RSP log and one fixed
post-source private tape. The actual early packets remain available in
the realizing history. -/
def ProtocolSourceLogRealized (S : QFHEScheme) (p : RSPPublicSetup) (cap : ℕ)
    (later : Str) (log : RSPAttemptLog) (w : Str × Transcript) : Prop :=
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  w.2.length = 2*N ∧ w.1.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later ∧
    protocolSourceLogOf S p cap w.1 w.2 = log

/-- The accepted continuation effect of an original grouped log. On logs
with no realization, the zero extension keeps this a positive contraction. -/
noncomputable def protocolGroupedSourceEffect {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str)
    (P : Prover) (decode : Str → Option O) (weight : O → ℝ) (later : Str) (log : RSPAttemptLog) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let n := 2*rspAttemptCount p.calibration p.modes.length p.defect
  if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
    let w := Classical.choose h
    nativeAcceptedWeightedEffect P (fun history => (V.next (V.view x w.1 history)).take (V.msgBound x))
      (fun history => (V.output (V.view x w.1 history)).bind decode) n (V.rounds x-n) w.2 weight
  else 0

/-- Every grouped log gives a positive contraction for a physical
bounded terminal test. -/
theorem protocolGroupedSourceEffect_isEffect {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (decode : Str → Option O) (weight : O → ℝ) (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1)
    (later : Str) (log : RSPAttemptLog) :
    IndependentEnsembleHybrid.IsEffect (protocolGroupedSourceEffect S p V x P decode weight later log) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  unfold protocolGroupedSourceEffect
  dsimp only
  split
  · exact nativeAcceptedWeightedEffect_isEffect P _ _ _ _ _ _ hWeight
  · exact ⟨Matrix.PosSemidef.zero,by rw [sub_zero]; exact Matrix.PosSemidef.one⟩

/-- A grouped source branch that fails the original shortage or score
check has zero terminal effect for every later quantum test. -/
theorem protocolGroupedSourceEffect_of_sourceChecks_false
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (p : RSPPublicSetup) (later : Str) (log : RSPAttemptLog) :
    let x := commonInput lam C
    (front.rounds x ≤ V.rounds x) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w →
      p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1)) →
    rspAttemptChecks p.calibration p.defect p.modes.length log = false →
    protocolGroupedSourceEffect S p V x P decode weight later log = 0 := by
  intro x hRounds hAccept hSetup hCheck
  unfold protocolGroupedSourceEffect
  dsimp only
  split
  next hReal =>
    let w := Classical.choose hReal
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    have hW : ProtocolSourceLogRealized S p (V.msgBound x) later log w := Classical.choose_spec hReal
    have hP := hSetup w hW
    have hFrontN : 2*N ≤ front.rounds x := by
      have hv := (hFront lam C w.1).2.2.2.2.2.2.1
      rw [← hP] at hv
      change front.rounds x = 2*N+1+_+_ at hv
      omega
    have hLen : w.2.length = 2*N := hW.1
    apply nativeAcceptedWeightedEffect_zero_of_suffix
    intro tail hSize
    have hAfter : tail.length = V.rounds x-2*N := hSize
    have hFull : (w.2++tail).length = V.rounds x := by
      rw [List.length_append,hLen,hAfter,Nat.add_sub_of_le (hFrontN.trans hRounds)]
    cases hout : V.output (V.view x w.1 (w.2++tail)) with
    | none => rfl
    | some data =>
      exfalso
      have hPass := hAccept w.1 (w.2++tail) (by rw [hout]; rfl)
      have hBoundary := hFront.sourceCoins_le_preparationOffset lam C w.1
      let p' := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1)
      have hLen' : w.2.length = 2*rspAttemptCount p'.calibration p'.modes.length p'.defect := by
        change p = p' at hP
        rw [← hP]
        exact hLen
      have hReplay := hFront.paired_source_replay_checks lam C w.1 w.1 w.2 w.2 tail
        hLen' hLen' hBoundary rfl rfl
      have hPassed := (hReplay.2 (hRounds.trans_eq hFull.symm)).2 hPass
      dsimp only at hPassed
      rw [← hP] at hPassed
      change rspAttemptChecks p.calibration p.defect p.modes.length (protocolSourceLogOf S p (front.msgBound x) w.1 w.2) = true at hPassed
      rw [← hCap,hW.2.2] at hPassed
      simp only [hCheck,Bool.false_eq_true] at hPassed
  · rfl

/-- Any original history realizing a grouped log yields exactly the
same accepted continuation as the grouped observable. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_eq_literal {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (p : RSPPublicSetup) (later : Str) (log : RSPAttemptLog) (tape : Str) (history : Transcript) :
    let x := commonInput lam C
    let n := 2*rspAttemptCount p.calibration p.modes.length p.defect
    p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length tape) →
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    protocolGroupedSourceEffect S p V x P decode weight later log =
      nativeAcceptedWeightedEffect P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
        (fun tr => (V.output (V.view x tape tr)).bind decode) n (V.rounds x-n) history weight := by
  intro x n hp hReal
  subst p
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length tape)
  unfold protocolGroupedSourceEffect
  dsimp only
  rw [dif_pos ⟨(tape,history),hReal⟩]
  have hRep := Classical.choose_spec (show ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w from ⟨(tape,history),hReal⟩)
  let w := Classical.choose (show ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w from ⟨(tape,history),hReal⟩)
  have hLength : history.length = n := hReal.1
  have hLength' : w.2.length = n := hRep.1
  have hTape : tape.drop ((rspAttemptCount p.calibration p.modes.length p.defect)*
      rspAttemptCoinWidth S p.security p.depth p.bits) =
    w.1.drop ((rspAttemptCount p.calibration p.modes.length p.defect)*
      rspAttemptCoinWidth S p.security p.depth p.bits) := hReal.2.1.trans hRep.2.1.symm
  have hLog : protocolSourceLogOf S p (V.msgBound x) tape history =
      protocolSourceLogOf S p (V.msgBound x) w.1 w.2 := hReal.2.2.trans hRep.2.2.symm
  exact (h.weightedEffect_eq P decode weight lam C tape w.1 history w.2 hLength hLength' hTape hLog).symm

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSyntheticPostBellCompiler


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
attribute [local irreducible] protocolScale

/-- A real post-Bell verifier callback is polynomial time on the opened
retained labels, private later tape, and chronological later records.
Independent advice supplies the encrypted history needed internally by
the original verifier. The source score and actual Bell command are
certified before entering this callback. -/
theorem protocolSyntheticPostBellCallbacksWith_polytime {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    {omitOutgoing : Bool}
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family omitOutgoing) (hV : V.IsPPT) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (lam : ℕ) (C : TargetCircuit) (originalTape : Str) (original : Transcript) (measured : RSPAttemptLog),
        let x := commonInput lam C
        let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let start := 2*N+1
        let cap := V.msgBound x
        let raw := original.map (fun row => row.2.take cap)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) originalTape raw
        let bell := raw.getD (2*N) []
        let after := V.rounds x-start
        ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits),
          original.length = start → measured.retainedLabels = log.retainedLabels →
          rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
          (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) originalTape raw = true) →
          let later := originalTape.drop sourceBits
          let request (tail : Transcript) := rspProtectedSyntheticRequest x later (A.attemptRow seed)
            measured.retained.reverse (A.attemptPadding seed (N-p.modes.length)) bell
            (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))
          (∀ tail : Transcript, tail.length = after → output (request tail) = encOpt (V.output (V.view x originalTape (original++tail)))) ∧
          (∀ tail : Transcript, tail.length < after →
            (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
            next (request tail) = V.next (V.view x originalTape (original++tail))) := by
  obtain ⟨next,output,hNext,hOutput,hCallbacks⟩ := rspProtectedSyntheticCallbacks_polytime V hV
  refine ⟨next,output,hNext,hOutput,?_⟩
  intro lam C originalTape original measured x plans p N sourceBits start cap raw log bell after A seed hOriginal hMeasured hSeed hPass later request
  have hCode : p.evalCode = sourceCircuit.code := congrArg COCircuit.code (hFront lam C originalTape).1
  have hValid : p.Valid := (hFront lam C originalTape).2.2.2.1
  let side : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  have hK : p.modes.length ≤ N := by
    have hKeep := (rspAttemptCount_honest_margins p.calibration p.modes.length p.defect hValid.1 hValid.2.1 hValid.2.2.1).1
    have hQ : rspKeepProbability p.calibration p.modes.length p.defect ≤ 1 := by
      unfold rspKeepProbability
      have hDen := rspCalibrationNumerator_pos p.calibration p.modes.length p.defect hValid.1 hValid.2.1 hValid.2.2.1
      refine (div_le_one (by exact_mod_cast pow_pos hDen 2)).mpr ?_
      exact_mod_cast rspKeepNumerator_le_denominator p.calibration p.modes.length p.defect hValid.1 hValid.2.2.1
    have hReal : (p.modes.length : ℝ) ≤ N := by
      change (4 : ℝ)*p.modes.length ≤ N*rspKeepProbability p.calibration p.modes.length p.defect at hKeep
      have hBound := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) N)
      linarith [Nat.cast_nonneg (α := ℝ) p.modes.length]
    exact_mod_cast hReal
  obtain ⟨axes,labels,hLabels,hMode⟩ := @rspVerifierAccepted_retainedLabels_mode S p.security p.depth p.bits p.calibration
    p.defect p.side side p.modes (sourceFirstDecoder p.evalCode) originalTape raw (hPass side)
  have hReplay := hSuffix.synthetic_view_eq lam C originalTape original A seed axes labels hCode hOriginal hK hSeed hMode hLabels hPass
  have hRows := A.attemptRows_eq_lookup seed p.modes axes labels measured hK (hMeasured.trans hLabels)
  have hCallback (tail : Transcript) := hCallbacks x later (A.attemptRow seed) measured.retained.reverse
    (A.attemptPadding seed (N-p.modes.length)) bell (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))
  have hCallbackAt (tail : Transcript) :
      next (request tail) = V.next (rspSyntheticView x later (A.attemptRows (N := N) seed p.modes axes labels) bell
        (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))) ∧
      output (request tail) = encOpt (V.output (rspSyntheticView x later (A.attemptRows (N := N) seed p.modes axes labels) bell
        (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap])))) := by
    rw [hRows]
    exact hCallback tail
  exact ⟨fun tail h => (hCallbackAt tail).2.trans (congrArg encOpt (hReplay.1 tail h)).symm,
    fun tail h hLive => (hCallbackAt tail).1.trans (hReplay.2 tail h hLive).symm⟩

/-- Compile the synthetic verifier with the complete later transcript. -/
theorem protocolSyntheticPostBellCallbacks_polytime {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacks S b V suffix offset family) (hV : V.IsPPT) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (lam : ℕ) (C : TargetCircuit) (originalTape : Str) (original : Transcript) (measured : RSPAttemptLog),
        let x := commonInput lam C
        let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let start := 2*N+1
        let cap := V.msgBound x
        let raw := original.map (fun row => row.2.take cap)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) originalTape raw
        let bell := raw.getD (2*N) []
        let after := V.rounds x-start
        ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits),
          original.length = start → measured.retainedLabels = log.retainedLabels →
          rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
          (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) originalTape raw = true) →
          let later := originalTape.drop sourceBits
          let request (tail : Transcript) := rspProtectedSyntheticRequest x later (A.attemptRow seed)
            measured.retained.reverse (A.attemptPadding seed (N-p.modes.length)) bell
            (tup (tail.flatMap fun row => [row.1.take cap,row.2.take cap]))
          (∀ tail : Transcript, tail.length = after → output (request tail) = encOpt (V.output (V.view x originalTape (original++tail)))) ∧
          (∀ tail : Transcript, tail.length < after →
            (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
            next (request tail) = V.next (V.view x originalTape (original++tail))) :=
  protocolSyntheticPostBellCallbacksWith_polytime hFront (omitOutgoing := false) hSuffix hV

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSyntheticResidualTail


set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeTapeTemplate
open SyntheticSuffixData
attribute [local irreducible] protocolScale rspProtectedAdviceRows

private theorem cvqcPrivate5_replayRequest_eq (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str))
    (cap : ℕ) (measured : List RSPRetainedPreparation) (bell : Str) (tail : Transcript) :
    rspProtectedSyntheticReplayRequest x later payload padding cap
      ([(tup (measured.map rspProtectedPreparationWord),bell)]++tail) =
      rspProtectedSyntheticRequest x later payload measured padding bell
        (tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap]))) := by
  rfl

/-- Read the protected initial label/Bell row and every copied later
reply through the native synthetic controller. The actual verifier
commands on live prefixes and the accepted terminal sample agree. -/
theorem protocolSyntheticResidualTail_polytime {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true) (hV : V.IsPPT) :
    ∃ send clipped finish normalized : Str → Str,
      PolyTimeComputable clipped ∧ PolyTimeComputable normalized ∧
      (∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap) ∧
      (∀ request, normalized request = encOpt (targetVerifierOption (finish request))) ∧
      ∀ (lam : ℕ) (C : TargetCircuit) (originalTape : Str) (original : Transcript) (measured : RSPAttemptLog),
        let x := commonInput lam C
        let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let start := 2*N+1
        let cap := V.msgBound x
        let raw := original.map (fun row => row.2.take cap)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) originalTape raw
        let bell := raw.getD (2*N) []
        let after := V.rounds x-start
        ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits),
          original.length = start → measured.retainedLabels = log.retainedLabels →
          rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
          (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) originalTape raw = true) →
          ∀ {header : ℕ} (labelPorts bellPorts : Template header) (a : Qubits header),
            instantiate a labelPorts = tup (measured.retained.reverse.map rspProtectedPreparationWord) →
            instantiate a bellPorts = bell →
            let data : SyntheticSuffixData header := ⟨x,originalTape.drop sourceBits,A.attemptRow seed,
              A.attemptPadding seed (N-p.modes.length),cap,labelPorts,bellPorts⟩
            let right := protectedInitialRecord labelPorts bellPorts a
            (∀ tail : Transcript, tail.length = after →
              V.output (V.view x originalTape (original++tail)) = data.terminalDecision finish (right++tail)) ∧
            (∀ tail : Transcript, tail.length < after →
              (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
              (V.next (V.view x originalTape (original++tail))).take cap =
                syntheticReplayNext send data.common data.later data.row data.padding data.messageCap (right++tail)) := by
  obtain ⟨send,finish,hSend,hFinish,hCallbacks⟩ := protocolSyntheticPostBellCallbacksWith_polytime hFront hSuffix hV
  obtain ⟨clip,hClip,hClipAt⟩ := clippedCallback_polytime hSend
  let normalized := (fun w => encOpt (targetVerifierOption w)) ∘ finish
  have hNormalized : PolyTimeComputable normalized := targetVerifierOption_polytime.comp hFinish
  refine ⟨send,clip,finish,normalized,hClip,hNormalized,hClipAt,fun _ => rfl,?_⟩
  intro lam C originalTape original measured x plans p N sourceBits start cap raw log bell after A seed hSize hMeasured hSeed hPass
    header labelPorts bellPorts a hLabels hBell data right
  let words := measured.retained.reverse
  let request (tail : Transcript) := rspProtectedSyntheticRequest x (originalTape.drop sourceBits)
    (A.attemptRow seed) words (A.attemptPadding seed (N-p.modes.length)) bell
    (tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap])))
  have hCall :
      (∀ tail : Transcript, tail.length = after →
        finish (request tail) = encOpt (V.output (V.view x originalTape (original++tail)))) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
        send (request tail) = V.next (V.view x originalTape (original++tail))) :=
    hCallbacks lam C originalTape original measured A seed hSize hMeasured hSeed hPass
  have hRight : right = [(tup (words.map rspProtectedPreparationWord),bell)] := by
    change [(instantiate a labelPorts,instantiate a bellPorts)] = _
    rw [hLabels,hBell]
  have hRequest (tail : Transcript) : rspProtectedSyntheticReplayRequest data.common data.later data.row data.padding data.messageCap (right++tail) =
      request tail := by
    rw [hRight,cvqcPrivate5_replayRequest_eq]
  constructor
  · intro tail hLen
    change _ = targetVerifierOption (finish (rspProtectedSyntheticReplayRequest data.common data.later data.row
      data.padding data.messageCap (right++tail)))
    rw [hRequest]
    have h := congrArg targetVerifierOption (hCall.1 tail hLen)
    rw [targetVerifierOption_encOpt] at h
    exact h.symm
  · intro tail hLen hLive
    change _ = (send (rspProtectedSyntheticReplayRequest data.common data.later data.row data.padding data.messageCap (right++tail))).take cap
    rw [hRequest]
    have h := hCall.2 tail hLen hLive
    exact (congrArg (List.take cap) h).symm

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparedBinaryGadget


set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 4100000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation PauliBinary GardenHose TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate6_Word (n : ℕ) := Fin n → ZMod 2

theorem flattenGadgetPacketKeys_binaryResourcePads {v : ℕ}
    (p : cvqcPrivate6_Word (PreparationTreeKind.cnotPair.resourceRows v) × cvqcPrivate6_Word (PreparationTreeKind.cnotPair.resourceRows v)) :
    flattenGadgetPacketKeys (PreparationTreeKind.cnotPair.binaryResourcePads v p) = p := by
  let E : Fin 32 × Fin (3*7^v) ≃ Fin (PreparationTreeKind.cnotPair.resourceRows v) := finProdFinEquiv
  have h (g : cvqcPrivate6_Word (PreparationTreeKind.cnotPair.resourceRows v)) (i : Fin (PreparationTreeKind.cnotPair.resourceRows v)) :
      g (PreparationTreeKind.cnotPair.flattenedResource v ((E.symm i).1,(finProdFinEquiv : Positions v ≃ _).symm (E.symm i).2)) = g i := by
    change g (E ((E.symm i).1,(finProdFinEquiv : Positions v ≃ _)
      ((finProdFinEquiv : Positions v ≃ _).symm (E.symm i).2))) = _
    rw [Equiv.apply_symm_apply,Prod.eta,Equiv.apply_symm_apply]
  exact Prod.ext (funext (h p.1)) (funext (h p.2))

/-- The binary root from the Four ledger, after the literal terminal
CNOT, is precisely the two ordered Section 10/11 member columns with
the native verifier's routed output pad table. -/
theorem wordPad_plainResourceColumn_decoratedPair (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : cvqcPrivate6_Word (PreparationTreeKind.cnotPair.resourceRows v) × cvqcPrivate6_Word (PreparationTreeKind.cnotPair.resourceRows v))
    (x : cvqcPrivate6_Word (PreparationTreeKind.cnotPair.resourceRows v)) :
    let final := gadgetTerminalPacketKeys (PreparationTreeKind.cnotPair.binaryResourcePads v p)
    (wordPadMatrix p *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order π) ((gadgetTerminalLayer v).pullback x) =
      ∏ m : Bool, indexedCipherColumn (reportPerm v π)
        (fun e : GadgetMemberEndpoint 2 => final (cnotGadgetEndpoints ((m,e.1),e.2)))
        (decoratedRoutedMember (m ^^ order) 0 1)
        (fun e q => packetBit ((bitsEquiv _ x) (gadgetTerminalLayout v (((m,e.1),e.2),finProdFinEquiv q)))) := by
  intro final
  let n := PreparationTreeKind.cnotPair.resourceRows v
  let e : Fin n ↪ Fin n := Function.Embedding.refl _
  let input : Qubits n := bitsEquiv _ x
  have h := congrFun (gadgetTerminalEval_honestIndexedPair e π order
    (PreparationTreeKind.cnotPair.binaryResourcePads v p) (fun _ => 1) (fun _ _ _ => rfl)) input
  rw [flattenGadgetPacketKeys_binaryResourcePads,← plainResourceColumn_cnotPair] at h
  let ψ (a : Qubits n) := (wordPadMatrix p *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order π)
    ((bitsEquiv _).symm (a ∘ e))
  change runLayered (gadgetTerminalCircuit v e) (fun y => ψ y * 1) input = _ at h
  simp only [mul_one] at h
  rw [gadgetTerminalCircuit_run] at h
  have hX : (bitsEquiv n).symm (input ∘ e) = x := (bitsEquiv n).symm_apply_apply _
  let write := bitsEquiv n ((gadgetTerminalLayer v).pullback x)
  have hRead : Steane.replaceBits e input write ∘ e = write := by
    funext q
    exact Steane.replaceBits_inside e input write q
  rw [hX] at h
  change (wordPadMatrix p *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order π)
    ((bitsEquiv n).symm (Steane.replaceBits e input write ∘ e)) = _ at h
  rw [hRead,show (bitsEquiv n).symm write = (gadgetTerminalLayer v).pullback x from (bitsEquiv n).symm_apply_apply _] at h
  exact h

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSourceAttemptGrouping


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- Grouping raw replies into attempts depends only on the messages sent
within the recorded window. -/
theorem attemptPathTranscript_congr (P : Prover) (left right : ℕ → Str)
    (start n : ℕ) (path : AttemptPath P start n)
    (h : ∀ j, start ≤ j → j < start+2*n → left j = right j) :
    attemptPathTranscript P left start n path = attemptPathTranscript P right start n path := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rcases path with ⟨⟨a,b⟩,tail⟩
    simp only [attemptPathTranscript,h start le_rfl (by omega),h (start+1) (by omega) (by omega)]
    exact congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (ih _ tail (fun j hj hk => h j (by omega) (by omega))))

/-- A weighted raw branch state uses precisely the two messages for
each attempt's measured replies. -/
theorem weightedAttemptPathState_congr (P : Prover) (left right : ℕ → Str) (scale : ℕ → ℂ)
    (i n : ℕ) (path : AttemptPath P (2*i) n) (ψ : QState P.n)
    (h : ∀ j, 2*i ≤ j → j < 2*i+2*n → left j = right j) :
    weightedAttemptPathState P left scale i n path ψ = weightedAttemptPathState P right scale i n path ψ := by
  induction n generalizing i ψ with
  | zero => rfl
  | succ n ih =>
    rcases path with ⟨⟨a,b⟩,tail⟩
    simp only [weightedAttemptPathState,h (2*i) le_rfl (by omega),h (2*i+1) (by omega) (by omega)]
    apply ih
    intro j hj hk
    exact h j (by omega) (by omega)

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval NativeLabel
open scoped Classical Matrix

/-- Evaluating the grouped source log on an original measured attempt
path gives its exact literal accepted continuation effect. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_eq_attemptPath {S : QFHEScheme} {b : ℕ}
    {V : ClassicalVerifier} {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (p : RSPPublicSetup) (later : Str)
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C)) :
    let x := commonInput lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (path : AttemptPath P 0 N) (msg : ℕ → Str),
      let tape := List.ofFn ((rspCoinTapeSections S p.security p.depth p.bits N).symm (setup,cipher)) ++ later
      let coins := rspSourceSectionCoins setup cipher
      let req := rspIndexedRequest p.calibration p.defect p.modes coins
      let out := (sourceInitialAttemptArrayEquiv P N).symm path
      let raw := nativeSourceRawArray P out
      let records := (List.finRange N).map fun i =>
        nativeSourceIndexedRecord (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins raw i.val
      let tr := attemptPathTranscript P msg 0 N path
      p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length tape) →
      protocolGroupedSourceEffect S p V x P decode weight later (nativeSourceGroupedLog p.modes.length req records) =
        nativeAcceptedWeightedEffect P (fun hist => (V.next (V.view x tape hist)).take (V.msgBound x))
          (fun hist => (V.output (V.view x tape hist)).bind decode) (2*N) (V.rounds x-2*N) tr weight := by
  intro x N setup cipher path msg tape coins req out raw records tr hp
  apply h.groupedEffect_eq_literal P decode weight lam C p later _ tape tr hp
  have hPath : sourceInitialAttemptArrayEquiv P N out = path := (sourceInitialAttemptArrayEquiv P N).apply_symm_apply path
  have hLog := nativeSourceGroupedLog_eq_literal P p.calibration p.defect p.modes setup cipher out later msg hPackets hCap hNine
  change nativeSourceGroupedLog p.modes.length req ((List.finRange N).map fun i =>
    nativeSourceIndexedRecord (sourceFirstDecoder sourceCircuit.code) p.calibration p.defect p.modes coins raw i.val) =
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder sourceCircuit.code)
      tape ((attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)).map fun row =>
        row.2.take (V.msgBound x)) at hLog
  rw [hPath,← hCode] at hLog
  refine ⟨?_,?_,hLog.symm⟩
  · change (attemptPathTranscript P msg 0 N path).length = 2*N
    rw [← (pathAttemptEquiv P 0 N).apply_symm_apply path,attemptPathTranscript_eq,pathTranscript_length]
  · let source := List.ofFn ((rspCoinTapeSections S p.security p.depth p.bits N).symm (setup,cipher))
    have hSource : source.length = N*rspAttemptCoinWidth S p.security p.depth p.bits := List.length_ofFn
    change (source++later).drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later
    rw [← hSource,List.drop_left]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSourceGroupedWindows


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel TriorthogonalCCZ
open scoped Classical Matrix
attribute [local irreducible] protocolScale

private theorem cvqcPrivate8_splitNativeSourceTape_word {a b c : ℕ} (h : c = a+b)
    (first : Qubits a) (second : Qubits b) :
    List.ofFn ((qubitsAppendEquiv a b).symm (first,second) ∘ Fin.cast h) = List.ofFn first ++ List.ofFn second := by
  rw [List.ofFn_congr h]
  exact List.ofFn_fin_append first second

/-- The all-real stopped window simulation, observed through the
grouped source record at its terminal boundary. -/
noncomputable def nativeGroupedSourceWindowValue {S : QFHEScheme} {κ L bits N : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (base : Fin N → RSPAttemptSetupCoins bits) (dummy : Fin N → RSPAttemptCipherCoins S κ L)
    (anchor : ℕ → Fin 9) (reference : Question 9) (ψ : QState P.n)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ :=
  let coins := rspSourceSectionCoins base dummy
  let choose := rspIndexedChoice C₀ modes.length d coins
  let windows := rspSourceKeepWindows choose modes.length N
  let req := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
  let axes := fun k h => sourceRequestAxes (req (windows.before[k]?.getD ([],0)).2 h)
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let pick := nativeWindowChoice reference decode anchor axes
  let finish := nativeSourceHistoryObservable P.n windows.before.length effect
  finish (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode req
    (fun i => nativeSourcePublicTransform S κ L first next pick i.val))

theorem nativeGroupedSourceWindowValue_eq_attemptPath {S : QFHEScheme} {κ L bits N : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (base : Fin N → RSPAttemptSetupCoins bits) (dummy : Fin N → RSPAttemptCipherCoins S κ L)
    (anchor : ℕ → Fin 9) (reference : Question 9) (ψ : QState P.n)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    nativeGroupedSourceWindowValue P decode C₀ d modes base dummy anchor reference ψ effect =
      ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L, ∑ path : AttemptPath P 0 N,
        let out := (sourceInitialAttemptArrayEquiv P N).symm path
        let record (i : Fin N) := nativeSourceIndexedRecord decode C₀ d modes (rspSourceSectionCoins base cipher)
          (nativeSourceRawArray P out) i.val
        let φ := weightedAttemptPathState P (rspSourceSectionMessages C₀ d modes base cipher)
          (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ
        (effect ((List.finRange N).map record) * Matrix.vecMulVec φ (star φ)).trace.re :=
  nativeSourceOriginalWindows_attemptPath_observable P decode C₀ d N modes base dummy anchor reference ψ effect

/-- The source contribution to the literal protocol test is the stopped
all-real window observable with the grouped accepted continuation. -/
theorem acceptedExpectation_protocolNativeSource_groupedWindows {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound) (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (width W : ℕ) (anchor : ℕ → Fin 9) (reference : Question 9)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hNext : ∀ tape (tr : Transcript), tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr))
    (hWidth : ∀ (seed : Qubits (V.coinLen (commonInput lam C))) (tr : Transcript),
      let x := commonInput lam C
      tr.length = V.rounds x → ∀ s : Str, V.output (V.view x (List.ofFn seed) tr) = some s → s.length = width) :
    let x := commonInput lam C
    let N := protocolPreparationPublicAttempts lam C
    let μ := protocolScale lam C.encode.length
    let κ := μ^b
    let L := protocolSourceDepth
    let bits := protocolCoinPrecision μ
    let sourceWidth := N*rspAttemptCoinWidth S κ L bits
    ∀ _hTape : V.coinLen x = sourceWidth+W,
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let p (extra : Qubits W) :=
      protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length (List.replicate sourceWidth false++List.ofFn extra))
    acceptedExpectation D (fun s => outDist V P lam C (some s)) =
      (((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹) *
        ∑ extra : Qubits W, ∑ base : Fin N → RSPAttemptSetupCoins bits,
          let modes := (p extra).modes
          let C₀ := (p extra).calibration
          let d := (p extra).defect
          let decode := sourceFirstDecoder sourceCircuit.code
          let coins := rspSourceSectionCoins base (fun _ => (default : RSPAttemptCipherCoins S κ L))
          let effect (records : List NativeSourcePublicRecord) :=
            protocolGroupedSourceEffect S (p extra) V x P
              (fun word : Str => nativeOutputWord width (some word))
              (fun o => D.accept (some (nativeOutputBits width o))) (List.ofFn extra)
              (nativeSourceGroupedLog modes.length (rspIndexedRequest C₀ d modes coins) records)
          nativeGroupedSourceWindowValue P decode C₀ d modes base (fun _ => (default : RSPAttemptCipherCoins S κ L))
            anchor reference (zeroState P.n) effect := by
  intro x N μ κ L bits sourceWidth hTape setupWidth p
  refine (acceptedExpectation_protocolNativeSource_reindex hFront hCap D P lam C width W hRounds hNext hWidth hTape).trans ?_
  apply congrArg (fun sum : ℝ => ((((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹)) * sum)
  apply Finset.sum_congr rfl
  intro extra _
  let later := List.ofFn extra
  let baseTape := List.replicate sourceWidth false ++ later
  let boundary := (offset x).length
  let plans := protocolRosterPlansFromTape lam C boundary baseTape
  let pub := family lam C
  let q := p extra
  let C₀ := q.calibration
  let d := q.defect
  let modes := q.modes
  let decode := sourceFirstDecoder sourceCircuit.code
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C boundary baseTape
  have hN : N = rspAttemptCount C₀ modes.length d :=
    (protocolPreparationPublicSetup_sameSizes pub b lam C (suffix x).length plans hGeo).2
  have hP : q = protocolPreparationFrontSetup pub b lam C (suffix x).length plans := rfl
  have hQκ : q.security = κ := rfl
  have hQL : q.depth = L := rfl
  have hQBits : q.bits = bits := rfl
  have hBoundary : sourceWidth ≤ boundary := by
    have hb := hFront.sourceCoins_le_preparationOffset lam C baseTape
    change rspAttemptCount C₀ modes.length d*rspAttemptCoinWidth S q.security q.depth q.bits ≤ boundary at hb
    rw [← hN,hQκ,hQL,hQBits] at hb
    exact hb
  obtain ⟨hCircuit,hFit,_,_,_,_,_,_,hMsgCap,_⟩ := hFront lam C baseTape
  have hCode : q.evalCode = sourceCircuit.code := congrArg (fun c : COCircuit => c.code) hCircuit
  have hPackets : SourcePacketsFit S κ L pub.packetSize pub.data pub.gates pub.reports := hFit
  have hVCap : V.msgBound x = rspHonestMessageCap q.side (rspAttemptCount C₀ modes.length d) pub.packetSize pub.reports+(suffix x).length := by
    rw [hCap]
    exact hMsgCap.trans (protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo)
  have hReports : pub.reports ≤ V.msgBound x := by rw [hVCap]; unfold rspHonestMessageCap; omega
  have hNine : 9 ≤ V.msgBound x := by rw [hVCap]; unfold rspHonestMessageCap; omega
  apply Finset.sum_congr rfl
  intro base _
  let dummy : Fin N → RSPAttemptCipherCoins S κ L := fun _ => default
  let baseCoins := rspSourceSectionCoins base dummy
  let effect (records : List NativeSourcePublicRecord) :=
    protocolGroupedSourceEffect S q V x P (fun word : Str => nativeOutputWord width (some word))
      (fun o => D.accept (some (nativeOutputBits width o))) later
      (nativeSourceGroupedLog modes.length (rspIndexedRequest C₀ d modes baseCoins) records)
  rw [nativeGroupedSourceWindowValue_eq_attemptPath]
  apply Finset.sum_congr rfl
  intro cipher _
  apply Finset.sum_congr rfl
  intro path _
  let source := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (base,cipher))
  let tape := source++later
  let splitMessages := rspSourceSectionMessages C₀ d modes base cipher
  let msg := protocolNativeSourceMessage S b suffix offset family lam C tape
  let coins := rspSourceSectionCoins base cipher
  let req := rspIndexedRequest C₀ d modes coins
  let out := (sourceInitialAttemptArrayEquiv P N).symm path
  let raw := nativeSourceRawArray P out
  let records := (List.finRange N).map fun i => nativeSourceIndexedRecord decode C₀ d modes coins raw i.val
  let tr := attemptPathTranscript P msg 0 N path
  have hSource : source.length = sourceWidth := List.length_ofFn
  let blank : Str := List.replicate sourceWidth false
  have hBase : blank.length = sourceWidth := List.length_replicate
  have hDrop : tape.drop sourceWidth = later := by change (source++later).drop sourceWidth = later; rw [← hSource,List.drop_left]
  have hBaseDrop : baseTape.drop sourceWidth = later := by
    change (blank++later).drop sourceWidth = later
    rw [← hBase,List.drop_left]
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceWidth boundary tape baseTape hBoundary (hDrop.trans hBaseDrop.symm)
  have hPlansQ : q = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length tape) := by
    change q = protocolPreparationFrontSetup pub b lam C (suffix x).length (protocolRosterPlansFromTape lam C boundary tape)
    rw [hPlans]
  have hTapeSplit : List.ofFn ((qubitsAppendEquiv sourceWidth W).symm
      ((rspCoinTapeSections S κ L bits N).symm (base,cipher),extra) ∘ Fin.cast hTape) = tape :=
    cvqcPrivate8_splitNativeSourceTape_word hTape _ _
  have hM (j : ℕ) (hj : j < 2*N) : msg j = splitMessages j := by
    have hm : msg j = rspIndexedMessage S q.security q.depth q.bits C₀ d modes tape j := by
      let row := protocolPreparationFrontSetup pub b lam C (suffix x).length (protocolRosterPlansFromTape lam C boundary tape)
      have hRow : row = q := hPlansQ.symm
      change rspIndexedMessage S row.security row.depth row.bits row.calibration row.defect row.modes tape j = _
      rw [hRow]
    rw [hm,hQκ,hQL,hQBits]
    exact rspSourceSectionMessages_parse C₀ d modes base cipher later j hj
  have hTr : tr.length = 2*N := by
    change (attemptPathTranscript P msg 0 N path).length = 2*N
    rw [← (pathAttemptEquiv P 0 N).apply_symm_apply path,attemptPathTranscript_eq,pathTranscript_length]
  have hLog := nativeSourceGroupedLog_eq_literal P C₀ d modes base cipher out later msg hPackets hReports hNine
  have hReplay : nativeSourceGroupedLog modes.length req records =
      protocolSourceLogOf S q (V.msgBound x) tape tr := by
    change nativeSourceGroupedLog modes.length req records =
      rspVerifierPrefixLog S q.security q.depth q.bits C₀ d modes (sourceFirstDecoder q.evalCode) tape
        (tr.map fun row => row.2.take (V.msgBound x))
    rw [hQκ,hQL,hQBits,hCode]
    change _ = rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
      ((attemptPathTranscript P msg 0 N path).map fun row => row.2.take (V.msgBound x))
    change nativeSourceGroupedLog modes.length req records = rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
      ((attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)).map fun row => row.2.take (V.msgBound x)) at hLog
    have hPath : sourceInitialAttemptArrayEquiv P N out = path := (sourceInitialAttemptArrayEquiv P N).apply_symm_apply path
    rw [hPath] at hLog
    exact hLog
  have hEffect : effect records =
      nativeAcceptedWeightedEffect P (fun hist => (V.next (V.view x tape hist)).take (V.msgBound x))
        (fun hist => nativeOutputWord width (V.output (V.view x tape hist))) (2*N) (V.rounds x-2*N) tr
        (fun o => D.accept (some (nativeOutputBits width o))) := by
    have hReq : rspIndexedRequest C₀ d modes baseCoins = req :=
      rspIndexedRequest_sections C₀ d modes base dummy cipher
    simp only [effect,hReq]
    have hReal : ProtocolSourceLogRealized S q (V.msgBound x) later (nativeSourceGroupedLog modes.length req records) (tape,tr) := by
      change tr.length = 2*rspAttemptCount C₀ modes.length d ∧
        tape.drop (rspAttemptCount C₀ modes.length d*rspAttemptCoinWidth S q.security q.depth q.bits) = later ∧ _
      rw [← hN,hQκ,hQL,hQBits]
      exact ⟨hTr,hDrop,hReplay.symm⟩
    have he := hSuffix.groupedEffect_eq_literal P (fun word : Str => nativeOutputWord width (some word))
      (fun o => D.accept (some (nativeOutputBits width o))) lam C q later _ tape tr hPlansQ hReal
    have hDecodeOut (value : Option Str) : (value.bind fun word => nativeOutputWord width (some word)) = nativeOutputWord width value := by
      cases value <;> rfl
    change protocolGroupedSourceEffect S q V x P (fun word : Str => nativeOutputWord width (some word))
        (fun o => D.accept (some (nativeOutputBits width o))) later (nativeSourceGroupedLog modes.length req records) =
      nativeAcceptedWeightedEffect P (fun hist => (V.next (V.view x tape hist)).take (V.msgBound x))
        (fun hist => (V.output (V.view x tape hist)).bind fun word => nativeOutputWord width (some word))
        (2*rspAttemptCount C₀ modes.length d) (V.rounds x-2*rspAttemptCount C₀ modes.length d) tr
        (fun o => D.accept (some (nativeOutputBits width o))) at he
    have hDecode :
        (fun hist : Transcript => (V.output (V.view x tape hist)).bind fun word => nativeOutputWord width (some word)) =
        (fun hist : Transcript => nativeOutputWord width (V.output (V.view x tape hist))) :=
      funext (fun hist => hDecodeOut (V.output (V.view x tape hist)))
    rw [← hN,hDecode] at he
    exact he
  have hState := weightedAttemptPathState_congr P msg splitMessages (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path
    (zeroState P.n) (fun j _ hj => hM j (by simpa only [Nat.mul_zero,Nat.zero_add] using hj))
  let oldTape := List.ofFn ((qubitsAppendEquiv sourceWidth W).symm
    ((rspCoinTapeSections S κ L bits N).symm (base,cipher),extra) ∘ Fin.cast hTape)
  let φ := weightedAttemptPathState P splitMessages (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path (zeroState P.n)
  let observe (seed : Str) :=
    let messages := protocolNativeSourceMessage S b suffix offset family lam C seed
    let ψ := weightedAttemptPathState P messages (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path (zeroState P.n)
    let history := attemptPathTranscript P messages 0 N path
    (nativeAcceptedWeightedEffect P (fun hist => (V.next (V.view x seed hist)).take (V.msgBound x))
      (fun hist => nativeOutputWord width (V.output (V.view x seed hist))) (2*N) (V.rounds x-2*N) history
      (fun o => D.accept (some (nativeOutputBits width o))) * Matrix.vecMulVec ψ (star ψ)).trace.re
  change observe oldTape = (effect records * Matrix.vecMulVec φ (star φ)).trace.re
  rw [show oldTape = tape from hTapeSplit,hEffect]
  unfold observe
  change (_ * Matrix.vecMulVec (weightedAttemptPathState P msg _ 0 N path (zeroState P.n))
    (star (weightedAttemptPathState P msg _ 0 N path (zeroState P.n)))).trace.re = _
  rw [hState]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGroupedReadout


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel
open scoped Classical Matrix

theorem protocolGroupedSourceEffect_weighted_trace {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (decode : Str → Option O) (later : Str) (log : RSPAttemptLog)
    (weight : O → ℝ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (protocolGroupedSourceEffect S p V x P decode weight later log * ρ).trace =
      ∑ o : O, (weight o : ℂ) *
        (protocolGroupedSourceEffect S p V x P decode (fun i => if i = o then 1 else 0) later log * ρ).trace := by
  by_cases h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w
  · simp only [protocolGroupedSourceEffect,dif_pos h]
    simp only [nativeAcceptedWeightedEffect_trace]
    apply Finset.sum_congr rfl
    intro o _
    have hCast (i : O) : (((if i = o then 1 else 0) : ℝ) : ℂ) = if i = o then 1 else 0 := by
      split <;> simp
    simp only [hCast,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · simp only [protocolGroupedSourceEffect,dif_neg h,Matrix.zero_mul,Matrix.trace_zero,mul_zero,Finset.sum_const_zero]

/-- The accepted original continuation on each output word, evaluated
on one common, possibly signed source prefix. It depends on the retained
source operator and verifier tape, with no choice of terminal test. -/
noncomputable def protocolNativeGroupedReadout (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier)
    (x : Str) (P : Prover) (k width : ℕ) (later : Str)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (ρ : NativeSourcePublicState P.n k) :
    Qubits width → ℂ :=
  fun o => nativeSourceHistoryObservableComplex P.n k
    (fun records => protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
      (fun i => if i = o then 1 else 0) later (log records)) ρ

/-- Every weighted test of the common finite readout is the corresponding
original grouped source effect. This remains exact for signed operators. -/
theorem protocolNativeGroupedReadout_weighted (S : QFHEScheme) (p : RSPPublicSetup)
    (V : ClassicalVerifier) (x : Str) (P : Prover) (k width : ℕ) (later : Str)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (ρ : NativeSourcePublicState P.n k) (weight : Qubits width → ℝ) :
    nativeSourceHistoryObservable P.n k
      (fun records => protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
        weight later (log records)) ρ =
      ∑ o, weight o * (protocolNativeGroupedReadout S p V x P k width later log ρ o).re := by
  rw [← nativeSourceHistoryObservableComplex_re]
  have hComplex :
      nativeSourceHistoryObservableComplex P.n k
        (fun records => protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
          weight later (log records)) ρ =
        ∑ o, (weight o : ℂ) * protocolNativeGroupedReadout S p V x P k width later log ρ o := by
    simp only [protocolNativeGroupedReadout,nativeSourceHistoryObservableComplex,Finsupp.lsum_apply,Finsupp.sum,
      LinearMap.coe_mk,AddHom.coe_mk]
    rw [show (∑ o, (weight o : ℂ) * ∑ h ∈ ρ.support,
      (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
        (fun i => if i = o then 1 else 0) later (log h) * referenceMarginal (nativeSourceLiveCore P.n k) (ρ h)).trace)
        = ∑ h ∈ ρ.support, ∑ o, (weight o : ℂ) *
          (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
            (fun i => if i = o then 1 else 0) later (log h) * referenceMarginal (nativeSourceLiveCore P.n k) (ρ h)).trace by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => protocolGroupedSourceEffect_weighted_trace S p V x P
      _ later (log h) weight (referenceMarginal (nativeSourceLiveCore P.n k) (ρ h))
  rw [hComplex,Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => Complex.re_ofReal_mul _ _

/-- Apply an arbitrary original quantum distinguisher to the accepted
grouped readout after embedding its finite alphabet into strings. -/
theorem acceptedExpectation_protocolNativeGroupedReadout (S : QFHEScheme) (p : RSPPublicSetup)
    (V : ClassicalVerifier) (x : Str) (P : Prover) (k width : ℕ) (later : Str)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (ρ : NativeSourcePublicState P.n k) (D : QDistinguisher) :
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits width)
      (fun o => (protocolNativeGroupedReadout S p V x P k width later log ρ o).re)) =
      nativeSourceHistoryObservable P.n k
        (fun records => protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
          (fun o => D.accept (some (nativeOutputBits width o))) later (log records)) ρ := by
  rw [acceptedExpectation_nativeOutput,protocolNativeGroupedReadout_weighted]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalMarkedMoment


set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 6200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped BigOperators Classical

/-- The original verifier's whole-clock marked moment under the paper's
exact independent mark and family law. The one correction includes the
finite dyadic tickets and the common QFHE estimation loss. -/
theorem protocolOriginalMarkedMoment_eventually {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η)
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    (reference : Question 9) (right : Bool) (q : Polynomial ℕ) :
    ∃ lam₀ : ℕ, ∀ lam C tape, lam₀ ≤ lam →
      ∀ (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let original := N*rspAttemptCoinWidth S p.security p.depth p.bits
      let s := 2*Real.log (128*63/((p.defect : ℝ)/K))
      ∀ (anchor : Fin N → Fin 9),
      sourceHistoryExactAverage (original := original) p.defect
        (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
          p.modes p.evalCode (V.msgBound x) anchor
          (fun c => if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted
            then Real.exp (s*c.failures.val) else 0)) ≤
        Real.exp ((101/100 : ℝ)*p.defect)+(4*(1+2*canonicalPreparationConstant)+2)*Real.exp (-(μ : ℝ)) := by
  obtain ⟨A,hA,hBound⟩ := protocolMarkedCompiler_scale hV hFront q
  obtain ⟨E,hE,ν,hResidual⟩ := protocolMarkedMoment_residual_eventually hV hFront (fun μ => (hη μ).le) hSecure 0 0 le_rfl
  have hWin := nativeRecordedSourceMoment_of_approximate_prefix_mixture_powerSecurity hS hη hSecure
  obtain ⟨τ,hMoment⟩ := nativeSourceHistoryCalibratedMoment hS hWin reference right A (E+1) hA (by positivity)
  obtain ⟨ζ,hRound⟩ := protocolCoinPrecision_weighted_error A 1 zero_le_one
  let M := ⌈canonicalPreparationConstant⌉₊
  refine ⟨max ν (max τ (max ζ M)),?_⟩
  intro lam C tape hlam P hP μ x plans p K N original s anchor
  have hLamμ : lam ≤ μ := by unfold μ protocolScale; omega
  have hμ₁ : 1 ≤ μ := by unfold μ protocolScale; omega
  have hτ : τ ≤ μ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hlam.trans hLamμ)
  have hζ : ζ ≤ μ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hlam.trans hLamμ)
  have hM : M ≤ μ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hlam.trans hLamμ)
  have hν := (le_max_left ν _).trans hlam
  have hC₀ : 1 ≤ p.calibration := hμ₁
  have hDefect : 0 < p.defect := by change 0 < 8*μ; omega
  have hValid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  have hDK : p.defect ≤ K := hValid.2.2.1
  have hConstant : canonicalPreparationConstant ≤ p.calibration :=
    (Nat.le_ceil canonicalPreparationConstant).trans (by exact_mod_cast hM)
  obtain ⟨hN,hR⟩ := hBound lam C tape P hP
  have hBitWidth : p.bits = protocolCoinPrecision μ := rfl
  have hDepth : p.defect = 8*μ := rfl
  have hRnd : (N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ 1 := by
    rw [hBitWidth]
    have h1 : (N : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) := hN
    have h2 := hRound μ hζ
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    exact (by simpa only [one_mul,div_eq_mul_inv] using h2 :
      Real.exp (A*(μ : ℝ)^2)*((2 : ℝ)^protocolCoinPrecision μ)⁻¹ ≤ Real.exp (-(μ : ℝ))).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  obtain ⟨hTest,hSecond,hPrep⟩ := protocolScheduledSource_report_fit hFront lam C tape
  have hRounded := hMoment μ hτ V P x p.evalCode p.calibration p.defect p.depth p.bits p.modes anchor hμ₁ hC₀ hDefect hDK
    hConstant hRnd hR hTest hSecond hPrep
  let pay (c : SourceCounters N K p.defect) :=
    if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted then Real.exp (s*c.failures.val) else 0
  let F := nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
    p.modes p.evalCode (V.msgBound x) anchor pay
  have hPars := rspMarkedMomentParameters p.calibration K p.defect p.bits hC₀ hDefect hDK hConstant
  have hr : (p.defect : ℝ)/(2*K) ∈ Set.Icc 0 1 := hPars.2.2.2.2.1
  have hs : 0 ≤ s := hPars.2.2.2.2.2.1
  have hPay (c : SourceCounters N K p.defect) : pay c ∈ Set.Icc 0 (Real.exp (s*p.defect)) := by
    unfold pay
    split
    · have h := Nat.le_of_lt_succ c.failures.isLt
      exact ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs)⟩
    · exact ⟨le_rfl,(Real.exp_pos _).le⟩
  have hF (a : NativeSourceHistoryInputs N K p.bits) : F a ∈ Set.Icc 0 (Real.exp (s*p.defect)) :=
    nativeSourceHistoryCounterPayoff_mem_Icc S reference right P p.calibration p.defect p.security p.depth p.modes
      p.evalCode (V.msgBound x) anchor a pay _ hPay
  have hExact := sourceHistoryExactAverage_le (original := original) p.defect (Real.exp (s*p.defect)) hr F hF
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  obtain ⟨hSide,hClock⟩ := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hCounts : (protocolPreparationPublicSetup lam C).modes.length = K := by
    rw [(protocolPreparationPublicSetup_valid lam C).2.2.2.2,hSide]
    exact hValid.2.2.2.2.symm
  let γ := Real.exp (-((E+1)*(μ : ℝ)^2))
  let ticket := ((2 : ℝ)^p.bits)⁻¹
  let ε := physicalDriftSlack p.bits (η μ) γ
  have hErr := hResidual lam C hν 0 le_rfl (by simp)
  rw [hCounts,hClock] at hErr
  have hCombined : Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε+121*K*ticket) ≤
      (4*(1+2*canonicalPreparationConstant)+2)*Real.exp (-(μ : ℝ)) := by
    dsimp only [s,ε,γ,ticket]
    rw [hDepth,hBitWidth]
    simpa only [mul_zero,add_zero] using hErr
  have hPhysical : sourceHistoryAverage (original := original) p.defect F ≤
      Real.exp ((101/100 : ℝ)*p.defect)+Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε) := by
    push_cast at hRounded
    exact hRounded
  change sourceHistoryExactAverage (original := original) p.defect F ≤ _
  refine hExact.trans ((add_le_add hPhysical le_rfl).trans ?_)
  push_cast
  rw [div_eq_mul_inv]
  change Real.exp ((101/100 : ℝ)*p.defect)+Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε)+
      Real.exp (s*p.defect)*((K : ℝ)*121*ticket) ≤ _
  have he : Real.exp ((101/100 : ℝ)*p.defect)+Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε)+
      Real.exp (s*p.defect)*((K : ℝ)*121*ticket) =
      Real.exp ((101/100 : ℝ)*p.defect)+Real.exp (s*p.defect)*(2*((N : ℝ)+1)^7*γ+2*N*ε+121*K*ticket) := by ring
  rw [he]
  exact add_le_add le_rfl hCombined

end QSampVerif.HNTest.NativeMeasurement

end


