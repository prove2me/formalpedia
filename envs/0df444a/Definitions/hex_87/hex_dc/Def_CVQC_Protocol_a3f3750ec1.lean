-- Prove2me | Definitions.hex_87.hex_dc.Def_CVQC_Protocol_a3f3750ec1
-- name    : CVQC_Protocol_a3f3750ec1
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:28:03.74218+00:00
-- url     : https://prove2.me/theorems/87dc53e7-c36a-55e2-8923-500266fe5f50
-- title:
--   Prepared Label Suffix
-- statement:
--   - **Prepared Label Suffix.** After successful preparation, the original authenticated evaluation uses the retained axes and labels, later private coins, and measured replies from Bell continuation and later stages.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolPreparedLabelSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedLabelSuffix.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedLabelSuffix.lean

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

import Definitions.hex_ba.hex_0f.Def_CVQC_Protocol_e311dedc00
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e
import Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d
import Definitions.hex_58.hex_9f.Def_CVQC_QuantumCircuits_78a26fb0a2



set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ _root_.QSampVerif.NativeEvalProgram NativeFixedTranscript
attribute [local irreducible] protocolScale

/-- After successful preparation, the original authenticated evaluation
uses the retained axes and labels, later private coins, and measured
replies from Bell continuation and later stages. -/
def ProtocolPreparedSuffixCallbacksUsing {A : Type} (labels : RSPAttemptLog → A) (S : QFHEScheme) (b : ℕ) (front V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript),
    let x := commonInput lam C
    let cut := front.rounds x+1
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape ((tr.take start).map fun row => row.2.take (V.msgBound x))
    let after := V.rounds x-cut
    left.length = cut → right.length = cut →
    (front.output (front.view x leftTape (left.take (front.rounds x)))).isSome = true →
    (front.output (front.view x rightTape (right.take (front.rounds x)))).isSome = true →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    labels (log leftTape left) = labels (log rightTape right) →
    (∀ j ≥ start, (left.getD j ([],[])).2.take (V.msgBound x) = (right.getD j ([],[])).2.take (V.msgBound x)) →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++replayTail omitOutgoing tail))) ∧
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++replayTail omitOutgoing tail)))

/-- Paired preparation histories with the same complete private labels. -/
abbrev ProtocolPreparedLabelSuffixCallbacksWith (S : QFHEScheme) (b : ℕ) (front V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ProtocolPreparedSuffixCallbacksUsing RSPAttemptLog.retainedLabels S b front V suffix offset family omitOutgoing

/-- Paired preparation histories with the same computation labels. -/
abbrev ProtocolPreparedComputationSuffixCallbacksWith (S : QFHEScheme) (b : ℕ) (front V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ProtocolPreparedSuffixCallbacksUsing RSPAttemptLog.computationLabels S b front V suffix offset family omitOutgoing

/-- Paired preparation suffixes carry the full later transcript. -/
def ProtocolPreparedLabelSuffixCallbacks (S : QFHEScheme) (b : ℕ) (front V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ProtocolPreparedLabelSuffixCallbacksWith S b front V suffix offset family false

theorem protocolPreparedComputationSuffixCallbacksWith_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (omitOutgoing : Bool) :
    ProtocolPreparedComputationSuffixCallbacksWith S b front V suffix offset family omitOutgoing := by
  intro lam C leftTape rightTape left right x cut boundary plans p N sourceBits start log after
    hLeft hRight hPassL hPassR hTape hLog hPrefixRaw
  let prep := front.rounds x
  let middle := beforeCCZ.rounds x
  let target := prior.rounds x
  let finish := V.rounds x
  have hBefore : middle = cut+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
  have hTargetClock : target = cut+protocolThroughCCZRounds lam C := (hClocks lam C).1
  have hEndClock : finish = cut+protocolThroughTargetRounds lam C := (hClocks lam C).2
  have hCutStart : start ≤ prep := by
    have h := (hFront lam C leftTape).2.2.2.2.2.2.1
    change prep = start+mbqcPlanEdgeRounds plans+_ at h
    omega
  have hMiddle : cut ≤ middle := by omega
  have hMidPrior : middle ≤ target := by rw [hBefore,hTargetClock,protocolThroughCCZRounds]; omega
  have hFinish : cut ≤ finish := by omega
  have hBoundary : sourceBits ≤ boundary := hFront.sourceCoins_le_preparationOffset lam C leftTape
  have hLater : leftTape.drop boundary = rightTape.drop boundary := by
    have he := congrArg (List.drop (boundary-sourceBits)) hTape
    simpa only [List.drop_drop,show sourceBits+(boundary-sourceBits) = boundary by omega] using he
  obtain ⟨_,_,hReveal,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary
    leftTape rightTape le_rfl hLater
  have hEqualLen (tail : Transcript) : (left++tail).length = (right++replayTail omitOutgoing tail).length := by
    simp only [List.length_append,hLeft,hRight,replayTail_length]
  have hAtLen (tail : Transcript) : (left++tail).length = cut+tail.length := by simp [hLeft]
  have hRaw (W : ClassicalVerifier) (eq : W.msgBound = V.msgBound) (tail : Transcript) (j : ℕ) (hj : start ≤ j) :
      ((left++tail).getD j ([],[])).2.take (W.msgBound x) = ((right++replayTail omitOutgoing tail).getD j ([],[])).2.take (W.msgBound x) := by
    rw [eq]
    by_cases h : j < cut
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left (hLeft.symm ▸ h),
        List.getElem?_append_left (hRight.symm ▸ h)] using hPrefixRaw j hj
    · have hl : left.length ≤ j := by omega
      have hr : right.length ≤ j := by omega
      rw [show ((left++tail).getD j ([],[])).2 = (tail.getD (j-cut) ([],[])).2 by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hl,hLeft],
        show ((right++replayTail omitOutgoing tail).getD j ([],[])).2 =
          ((replayTail omitOutgoing tail).getD (j-cut) ([],[])).2 by
          simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hr,hRight],replayTail_snd_getD]
  have hTrims (tail : Transcript) (j : ℕ) (hj : cut ≤ j) :
      (left++tail).take j = left++tail.take (j-cut) ∧ (right++replayTail omitOutgoing tail).take j = right++replayTail omitOutgoing (tail.take (j-cut)) := by
    constructor
    · rw [List.take_append,List.take_of_length_le (hLeft.symm ▸ hj),hLeft]
    · rw [List.take_append,List.take_of_length_le (hRight.symm ▸ hj),hRight,replayTail_take]
  have hPrepL (tail : Transcript) : (front.output (front.view x leftTape ((left++tail).take prep))).isSome = true := by
    rw [List.take_append,show prep-left.length = 0 by change left.length = prep+1 at hLeft; omega,List.take_zero,List.append_nil]
    exact hPassL
  have hPrepR (tail : Transcript) : (front.output (front.view x rightTape ((right++replayTail omitOutgoing tail).take prep))).isSome = true := by
    rw [List.take_append,show prep-right.length = 0 by change right.length = prep+1 at hRight; omega,List.take_zero,List.append_nil]
    exact hPassR
  have hBank (W : ClassicalVerifier) (hEq : W.msgBound = V.msgBound) (tail : Transcript) :
      ∃ perm roster, roster.length = (protocolPreparationJobs lam C).length ∧
        bank (W.view x leftTape (left++tail)) = tup [perm,tup roster] ∧
        bank (W.view x rightTape (right++replayTail omitOutgoing tail)) = tup [perm,tup roster] := by
    have hHead (past extra : Transcript) (hp : past.length = cut) : (past++extra).take start = past.take start := by
      rw [List.take_append,show start-past.length=0 by change past.length = prep+1 at hp; omega,
        List.take_zero,List.append_nil]
    have hCap := hEq.trans hFrontMsg
    obtain ⟨hGeo,hBase,hFit⟩ := hLayout lam C
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    have hLen : prep ≤ (left++tail).length := by rw [hAtLen]; change prep ≤ prep+1+tail.length; omega
    have hLenR : prep ≤ (right++replayTail omitOutgoing tail).length := (hEqualLen tail) ▸ hLen
    obtain ⟨_,hCode⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C leftTape (left++tail) base ambient
      hGeo hBase (hFit leftTape) hLen (hPrepL tail)
    have hKeysEq := protocolCCZBank_eq_of_computationLabels hFront hAuth hCap lam C leftTape rightTape
      (left++tail) (right++replayTail omitOutgoing tail) base ambient hGeo hBase (hFit leftTape) hLen hLenR (hPrepL tail) (hPrepR tail)
      hBoundary hTape (by
        change (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) leftTape (((left++tail).take start).map fun row => row.2.take (W.msgBound x))).computationLabels =
          (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) rightTape (((right++replayTail omitOutgoing tail).take start).map fun row => row.2.take (W.msgBound x))).computationLabels
        rw [hHead left tail hLeft,hHead right (replayTail omitOutgoing tail) hRight,hEq]
        exact hLog) (fun j hj => congrArg (fun w : Str => w.getD 0 false) (hRaw W hEq tail j hj))
    refine ⟨_,_,?_,hCode,hKeysEq.symm.trans hCode⟩
    simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
  have hBeforeCap : beforeCCZ.msgBound = V.msgBound := hRun.2.2.2.2.2.symm.trans hMsg.symm
  have hFourAt (tail : Transcript) :
      beforeCCZ.next (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.next (beforeCCZ.view x rightTape (right++replayTail omitOutgoing tail)) ∧
      beforeCCZ.output (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.output (beforeCCZ.view x rightTape (right++replayTail omitOutgoing tail)) := by
    have hLen : prep ≤ (left++tail).length := by
      rw [hAtLen]
      exact (Nat.le_add_right prep 1).trans (Nat.le_add_right ..)
    exact hFour lam C leftTape rightTape (left++tail) (right++replayTail omitOutgoing tail) hLen (hEqualLen tail) ⟨hReveal,hOrder⟩
      ((hPrepL tail).trans (hPrepR tail).symm) (fun _ => hBank beforeCCZ hBeforeCap tail)
      (fun j hj => hRaw beforeCCZ hBeforeCap tail j (by change prep+1 ≤ j at hj; omega))
  have hCCZAt (tail : Transcript) (hLen : middle ≤ (left++tail).length) :
      ((left++tail).length < target → prior.next (prior.view x leftTape (left++tail)) =
        prior.next (prior.view x rightTape (right++replayTail omitOutgoing tail))) ∧
      prior.output (prior.view x leftTape (left++tail)) = prior.output (prior.view x rightTape (right++replayTail omitOutgoing tail)) ∧
      retained (prior.view x leftTape (left++tail)) = retained (prior.view x rightTape (right++replayTail omitOutgoing tail)) := by
    have hPair := hTrims tail middle hMiddle
    have hAccepted := (hFourAt (tail.take (middle-cut))).2
    rw [← hPair.1,← hPair.2] at hAccepted
    obtain ⟨hNext,hOut,hRetained⟩ := hCCZ lam C leftTape rightTape (left++tail) (right++replayTail omitOutgoing tail) hLen (hEqualLen tail)
      hOrder ((hPrepL tail).trans (hPrepR tail).symm) hAccepted
      (fun _ => by obtain ⟨perm,roster,_,hL,hR⟩ := hBank prior hMsg.symm tail; exact hL.trans hR.symm)
      (fun j hj => hRaw prior hMsg.symm tail j (by change middle ≤ j at hj; omega))
    exact ⟨hNext,hOut,hRetained (hPrepL tail)⟩
  have hTargetAt (tail : Transcript) (hLen : target ≤ (left++tail).length) :
      (finish ≤ (left++tail).length → V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++replayTail omitOutgoing tail))) ∧
      ((prior.output (prior.view x leftTape ((left++tail).take target))).isSome = true →
        (left++tail).length < finish → V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++replayTail omitOutgoing tail))) := by
    have hPair := hTrims tail target (hMiddle.trans hMidPrior)
    have hAccepted := (hCCZAt (tail.take (target-cut)) (by
      rw [← hPair.1,List.length_take,Nat.min_eq_left hLen]
      exact hMidPrior)).2.1
    rw [← hPair.1,← hPair.2] at hAccepted
    apply hTarget lam C leftTape rightTape (left++tail) (right++replayTail omitOutgoing tail) hLen (hEqualLen tail)
      (congrArg Option.isSome hAccepted) hOrder
    · intro _
      obtain ⟨perm,roster,_,hL,hR⟩ := hBank V rfl tail
      have hRetained := (hCCZAt tail (hMidPrior.trans hLen)).2.2
      exact ⟨hL.trans hR.symm,by simpa only [ClassicalVerifier.view, hMsg] using hRetained⟩
    · intro j hj
      exact hRaw V rfl tail j (by change middle ≤ j at hj; omega)
  constructor
  · intro tail ht
    have hL : (left++tail).length = finish := by rw [hAtLen,ht]; change cut+(finish-cut) = finish; omega
    exact (hTargetAt tail (by rw [hL,hTargetClock,hEndClock,protocolThroughTargetRounds]; omega)).1 hL.ge
  · intro tail ht hExtra
    have hFin : (left++tail).length < finish := by rw [hAtLen]; change tail.length < finish-cut at ht; omega
    by_cases hBeforeCCZ : (left++tail).length < middle
    · have hBefore := hBeforeCCZ.trans_le hMidPrior
      rw [hNextPrior lam C leftTape _ hBefore,hNextPrior lam C rightTape _ (by rwa [← hEqualLen tail]),
        hRun.2.2.2.2.1 x leftTape _ hBeforeCCZ,
        hRun.2.2.2.2.1 x rightTape _ (by rwa [← hEqualLen tail])]
      exact (hFourAt tail).1
    by_cases hPrior : (left++tail).length < target
    · rw [hNextPrior lam C leftTape _ hPrior,hNextPrior lam C rightTape _ (by rwa [← hEqualLen tail])]
      exact (hCCZAt tail (Nat.le_of_not_gt hBeforeCCZ)).1 hPrior
    · have hLen := Nat.le_of_not_gt hPrior
      obtain ⟨extra,_,hPass⟩ := hExtra
      have hp := hAcceptPrior lam C leftTape (left++tail++extra) hPass
      have hTake : ((left++tail)++extra).take target = (left++tail).take target := by
        rw [List.take_append,show target-(left++tail).length = 0 by omega,List.take_zero,List.append_nil]
      change (prior.output (prior.view x leftTape (((left++tail)++extra).take target))).isSome = true at hp
      rw [hTake] at hp
      exact (hTargetAt tail hLen).2 hp hFin

theorem protocolPreparedLabelSuffixCallbacksWith_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (omitOutgoing : Bool) :
    ProtocolPreparedLabelSuffixCallbacksWith S b front V suffix offset family omitOutgoing := by
  intro lam C leftTape rightTape left right x cut boundary plans p N sourceBits start log after
    hLeft hRight hPassL hPassR hTape hLog hPrefixRaw
  exact protocolPreparedComputationSuffixCallbacksWith_of_pair hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hFrontMsg
    hClocks hNextPrior hAcceptPrior omitOutgoing lam C leftTape rightTape left right hLeft hRight hPassL hPassR hTape
    (rspComputationLabels_eq_of_retainedLabels (log leftTape left) (log rightTape right) hLog) hPrefixRaw

theorem protocolPreparedLabelSuffixCallbacks_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family :=
  protocolPreparedLabelSuffixCallbacksWith_of_pair hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hFrontMsg
    hClocks hNextPrior hAcceptPrior false

/-- The same two prepared label histories induce equal accepted effects
on every quantum payload through the literal remaining circuits. -/
theorem ProtocolPreparedLabelSuffixCallbacks.effect_eq
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family)
    (P : Prover) (event : Finset Str) (lam : ℕ) (C : TargetCircuit)
    (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let cut := front.rounds x+1
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length leftTape)
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape ((tr.take start).map fun row => row.2.take (V.msgBound x))
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let accept (tape : Str) (tr : Transcript) := acceptedEvent (V.output (V.view x tape tr)) event
    left.length = cut → right.length = cut →
    (front.output (front.view x leftTape (left.take (front.rounds x)))).isSome = true →
    (front.output (front.view x rightTape (right.take (front.rounds x)))).isSome = true →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).retainedLabels = (log rightTape right).retainedLabels →
    (∀ j ≥ start, (left.getD j ([],[])).2.take (V.msgBound x) = (right.getD j ([],[])).2.take (V.msgBound x)) →
    adaptiveEffect P (next leftTape) (accept leftTape) cut (V.rounds x-cut) left =
      adaptiveEffect P (next rightTape) (accept rightTape) cut (V.rounds x-cut) right := by
  intro x cut p N sourceBits start log next accept hLeft hRight hPassL hPassR hTape hLabels hRaw
  obtain ⟨hOut,hNext⟩ := h lam C leftTape rightTape left right hLeft hRight hPassL hPassR hTape hLabels hRaw
  apply adaptiveEffect_congr_accepting_suffix
  · intro tail ht hLive
    obtain ⟨extra,hLen,hAccept⟩ := hLive
    have hSome : (V.output (V.view x leftTape (left++tail++extra))).isSome = true := by
      unfold accept at hAccept
      cases he : V.output (V.view x leftTape (left++tail++extra)) with
      | none => rw [he] at hAccept; simp [acceptedEvent] at hAccept
      | some a => rfl
    exact congrArg (List.take (V.msgBound x)) (hNext tail ht ⟨extra,hLen,hSome⟩)
  · intro tail ht
    exact congrArg (fun o => acceptedEvent o event) (hOut tail ht)

end QSampVerif.HNTest.NativeMeasurement


