-- Prove2me | Definitions.hex_6d.hex_10.Def_CVQC_StatePreparation_c1b6b1027c
-- name    : CVQC_StatePreparation_c1b6b1027c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:54:21.197851+00:00
-- url     : https://prove2.me/theorems/6d10943f-f607-580c-bbba-918a5df9a70f
-- title:
--   Source Ordered Budget
-- statement:
--   - **Source Ordered Budget.** Each earlier physical call appears once before the selected ciphertext. The prefix also pays for the one actual tape seed.
--   - **Source Original Bell Terminal.** The copied native Bell and post-Bell circuit gives the original accepted suffix on the exact Bell report, including omitted steps.
--   - **Source Reconstructed Phase Paths.** Both original reconstructed modes keep the raw first reply alongside the exact newly reconstructed private label and live ket.
--   - **Source Retained Grouped Cut.** The original physical challenge can finish using the grouped effect on exactly the local raw records produced by its circuit.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceOrderedBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOrderedBudget.lean), [Lem_QSampVerif_NativeSourceOriginalBellTerminal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOriginalBellTerminal.lean), [Lem_QSampVerif_NativeSourceReconstructedPhasePaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceReconstructedPhasePaths.lean), [Lem_QSampVerif_NativeSourceRetainedGroupedCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceRetainedGroupedCut.lean), [Lem_QSampVerif_NativeSourceSelectedPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSelectedPlacement.lean), [Lem_QSampVerif_NativeSourceCanonicalBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceCanonicalBell.lean), [Lem_QSampVerif_NativeSourceCanonicalSavedPhase](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceCanonicalSavedPhase.lean), [Lem_QSampVerif_NativeSourceChallengeAdvice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceChallengeAdvice.lean), [Lem_QSampVerif_NativeSourceChallengeSlot](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceChallengeSlot.lean), [Lem_QSampVerif_NativeSourceCutBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceCutBudget.lean), [Lem_QSampVerif_NativeSourceForcedPhasePaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceForcedPhasePaths.lean), [Lem_QSampVerif_NativeSourceLocalCosts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLocalCosts.lean), [Lem_QSampVerif_NativeSourceLowPristineOperators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLowPristineOperators.lean), [Lem_QSampVerif_NativeSourceRealPhaseAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceRealPhaseAverage.lean), [Lem_QSampVerif_NativeSourceSavedPhasePaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSavedPhasePaths.lean), [Lem_QSampVerif_NativeSourceUnretainedPhaseAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceUnretainedPhaseAverage.lean), [Lem_QSampVerif_NativeSourceChallengeAdviceCall](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceChallengeAdviceCall.lean), [Lem_QSampVerif_NativeSourceClockChallengeExperiment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceClockChallengeExperiment.lean), [Lem_QSampVerif_NativeSourceIdealRetainedAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceIdealRetainedAverage.lean), [Lem_QSampVerif_NativeSourceLiteralChallenge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLiteralChallenge.lean), [Lem_QSampVerif_NativeSourceLoggedPhaseBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLoggedPhaseBudget.lean), [Lem_QSampVerif_NativeSourceLowSignedHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLowSignedHistory.lean), [Lem_QSampVerif_NativeSourceMinorityCountBound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMinorityCountBound.lean), [Lem_QSampVerif_NativeSourceOrdinaryLoggedPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOrdinaryLoggedPaths.lean), [Lem_QSampVerif_NativeSourceReconstructedLoggedPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceReconstructedLoggedPaths.lean), [Lem_QSampVerif_NativeSourceSavedLoggedPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSavedLoggedPaths.lean), [Lem_QSampVerif_NativeSourceSelectedClockDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSelectedClockDensity.lean), [Lem_QSampVerif_NativeSourceFixedClockStages](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFixedClockStages.lean), [Lem_QSampVerif_NativeSourceIdealClockCall](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceIdealClockCall.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOrderedBudget.lean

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

import Definitions.hex_d5.hex_b0.Def_CVQC_StatePreparation_31eefb99ad
import Definitions.hex_1f.hex_27.Def_CVQC_StatePreparation_eeb1f747ee
import Definitions.hex_0a.hex_48.Def_CVQC_StatePreparation_63e1b17c21
import Definitions.hex_ab.hex_4a.Def_CVQC_StatePreparation_4d3c822c75
import Definitions.hex_87.hex_4b.Def_CVQC_StatePreparation_7b66a60641
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_1e.hex_90.Def_CVQC_StatePreparation_292ddfb37f
import Definitions.hex_1f.hex_9a.Def_CVQC_StatePreparation_9523ccd997
import Definitions.hex_36.hex_45.Def_CVQC_StatePreparation_d58239e72c
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_aa.hex_1b.Def_CVQC_StatePreparation_e7f53342f9


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOrderedBudget


set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private theorem cvqcPrivate1_nativeSourceOrderedBound_append {n : ℕ} (C D : Layered n) :
    numInstr (C++D) = numInstr C+numInstr D := by simp [numInstr]

private theorem cvqcPrivate1_nativeSourceOrderedBound_flatMap {A : Type*} {n : ℕ} (C : A → Layered n)
    (xs : List A) (bound : ℕ) (h : ∀ x ∈ xs, numInstr (C x) ≤ bound) :
    numInstr (xs.flatMap C) ≤ xs.length * bound := by
  induction xs with
  | nil => simp [numInstr]
  | cons x xs ih =>
    rw [List.flatMap_cons,cvqcPrivate1_nativeSourceOrderedBound_append,List.length_cons,Nat.add_mul,one_mul,add_comm _ bound]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Each earlier physical call appears once before the selected
ciphertext. The prefix also pays for the one actual tape seed. -/
theorem nativeSourceOrderedPrefix_size_le {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m)
    (a : Qubits tape) (G : ℕ) (hG : ∀ i, numInstr (T i).circuit ≤ G) :
    numInstr (nativeSourceTapeOrderedPrefix live width T slot cut chart a) ≤ tape + cut.val * G := by
  unfold nativeSourceTapeOrderedPrefix
  rw [cvqcPrivate1_nativeSourceOrderedBound_append]
  apply Nat.add_le_add (nativeSourceTapeInitialize_size a)
  have h := cvqcPrivate1_nativeSourceOrderedBound_flatMap
    (fun j : Fin cut.val => ((T (Fin.castLE cut.isLt.le j)).placed (chart j) (slot (Fin.castLE cut.isLt.le j))).circuit)
    (List.finRange cut.val) G (fun j _ => by
      change numInstr (Steane.embedCircuit _ (Steane.embedCircuit _ (T (Fin.castLE cut.isLt.le j)).circuit)) ≤ G
      simpa only [NativeRoutedLookup.embedCircuit_numInstr] using hG (Fin.castLE cut.isLt.le j))
  simpa only [List.length_finRange] using h

/-- Each later physical call appears once after the selected
ciphertext, followed by the same terminal verifier circuit. -/
theorem nativeSourceOrderedSuffix_size_le {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m)
    (W : Layered (m+tape)) (G : ℕ) (hG : ∀ i, numInstr (T i).circuit ≤ G) :
    let stages := List.ofFn fun i => (T i).placed (chart i.succ) (slot i)
    numInstr (((stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit)++W) ≤
      (N-(cut.val+1))*G+numInstr W := by
  intro stages
  rw [cvqcPrivate1_nativeSourceOrderedBound_append]
  apply Nat.add_le_add_right
  have h := cvqcPrivate1_nativeSourceOrderedBound_flatMap NativeSourceRecordedStage.circuit (stages.drop (cut.val+1)) G
    (fun st hst => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hst)
      change numInstr (Steane.embedCircuit _ (Steane.embedCircuit _ (T j).circuit)) ≤ G
      simpa only [NativeRoutedLookup.embedCircuit_numInstr] using hG j)
  simpa only [List.length_drop,stages,List.length_ofFn] using h

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOriginalBellTerminal


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMeasurement NativeFixedTranscript IndependentEnsembleHybrid
open scoped Classical Matrix

private theorem cvqcPrivate2_nativeSourceBellQuad_trace {n : ℕ} (E : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    (E * Matrix.vecMulVec ψ (star ψ)).trace.re = (quad E ψ).re := by
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,quad,dotProduct_comm]

/-- The copied native Bell and post-Bell circuit gives the original
accepted suffix on the exact Bell report, including omitted steps. -/
theorem nativeSourceOriginalBellTerminal_event {size tape p : ℕ}
    (V : ClassicalVerifier) (P : Prover) (D : QDistinguisher) (x actualTape : Str) (width stop rounds : ℕ)
    (history : Transcript) (msg : Str) (check : Str → Bool)
    (slot : Fin size ↪ Fin tape) (record : Qubits size) (ψ : QState P.n)
    (C : Layered (P.n+tape)) (ok : Fin tape) (place : Fin (P.n+tape) ↪ Fin p) (W : Layered p) (answer : Fin p) :
    let first := markedOriginalStep P stop
    let seed := Steane.replaceBits slot (fun _ => false) record
    let entry := (nativeSourceTapeSlicePlacement P.n slot).trans (sourceTapeChartPlacement (coreWire P.n p) tape)
    ∀ (write : Qubits first.outW.length → Qubits tape),
      Function.Injective write →
      (runLayered C (withPacket ψ seed) = ∑ raw : Qubits first.outW.length,
        withPacket (response (some first) msg ψ raw) (write raw)) →
      (∀ raw, write raw ok = check (List.ofFn raw)) →
      (∀ raw : Qubits first.outW.length, check (List.ofFn raw) = true → ∀ tail : Transcript, tail.length = rounds →
        ∀ s, V.output (V.view x actualTape ((history++[(msg,List.ofFn raw)])++tail)) = some s → s.length = width) →
      (∀ raw, check (List.ofFn raw) = true → ∀ φ : QState P.n,
        (∑ y : Qubits p, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write raw))) y‖^2 else 0) =
          acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x actualTape (stop+1) rounds
            (history++[(msg,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) s).re)) →
      let bell := Steane.embedCircuit (sourceTapeChartPlacement (coreWire P.n p) tape) C
      let suffix := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin P.n)) place W
      let e := (nativeSourceTerminalPlacement (coreWire P.n tape) ((coreWire P.n tape).trans place)).trans
        (nativeSourceTerminalOrder P.n tape p).toEmbedding
      let checks : List (Fin (P.n+p+tape) × Bool) := [(packetWire (P.n+p) tape ok,true),(e answer,true)]
      (∑ y : Qubits (P.n+p+tape), if checks.all (fun t => y t.1 == t.2) then
        ‖runLayered (bell++suffix) (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) =
      ∑ raw : Outcome P.steps[stop]?,
        let report := reply P.steps[stop]? raw
        let φ := response P.steps[stop]? msg ψ raw
        if check report then acceptedExpectation D (fun s =>
          (verifierAcceptedSuffix V P x actualTape (stop+1) rounds (history++[(msg,report)])
            (Matrix.vecMulVec φ (star φ)) s).re) else 0 := by
  intro first seed entry write hWrite hBell hVote hWidth hPost bell suffix e checks
  let send (tr : Transcript) := (V.next (V.view x actualTape tr)).take (V.msgBound x)
  let output (tr : Transcript) := nativeOutputWord width (V.output (V.view x actualTape tr))
  let weight (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  let before (raw : Qubits first.outW.length) := history++[(msg,List.ofFn raw)]
  let E (raw : Qubits first.outW.length) := nativeAcceptedWeightedEffect P send output (stop+1) rounds (before raw) weight
  have hBorn (r : Qubits first.outW.length) (hr : check (List.ofFn r) = true) (φ : QState P.n) :
      acceptedExpectation D (fun s =>
        (verifierAcceptedSuffix V P x actualTape (stop+1) rounds (before r) (Matrix.vecMulVec φ (star φ)) s).re) =
        (quad (E r) φ).re := by
    rw [acceptedExpectation_verifierAcceptedSuffix D V P x actualTape (stop+1) rounds width (before r) _ (hWidth r hr)]
    exact cvqcPrivate2_nativeSourceBellQuad_trace (E r) φ
  have hAcceptance (y : Qubits (P.n+p+tape)) :
      checks.all (fun t => y t.1 == t.2) = (y (packetWire (P.n+p) tape ok) && y (e answer)) := by
    simp [checks]
  have hInit : Steane.onRegister entry (withPacket ψ record) =
      withPacket (Steane.onRegister (coreWire P.n p) ψ) seed :=
    nativeSourceBellTerminal_initial slot record ψ
  simp only [hAcceptance,hInit]
  have h := nativeSourceBellCopiedSuffix_event_onPass C ok seed ψ write hWrite
    (fun r => response (some first) msg ψ r) (fun r => check (List.ofFn r)) hBell hVote
    place W (fun y => y answer) E (fun raw hPass φ => (hPost raw hPass φ).trans (hBorn raw hPass φ))
  refine h.trans ?_
  let equiv := originalStepOutcomeEquiv P stop
  let eval (r : Qubits first.outW.length) := if check (List.ofFn r) then
    (quad (E r) (response (some first) msg ψ r)).re else 0
  change (∑ r, eval r) = _
  rw [← equiv.sum_comp eval]
  refine Finset.sum_congr rfl fun raw _ => ?_
  unfold eval
  rw [originalStepOutcomeEquiv_response]
  by_cases hPass : check (List.ofFn (equiv raw)) = true
  · rw [if_pos hPass]
    have hWord := originalStepOutcomeEquiv_word P stop raw
    have hCheck : check (reply P.steps[stop]? raw) = true :=
      (congrArg check hWord).symm.trans hPass
    rw [if_pos hCheck]
    have h := (hBorn (equiv raw) hPass (response P.steps[stop]? msg ψ raw)).symm
    simpa only [before,equiv,originalStepOutcomeEquiv_word] using h
  · have hWord := originalStepOutcomeEquiv_word P stop raw
    have hCheck : check (reply P.steps[stop]? raw) ≠ true :=
      fun h => hPass ((congrArg check hWord).trans h)
    rw [if_neg hPass,if_neg hCheck]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceReconstructedPhasePaths


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhaseBranchKet nativeSourcePhaseKetStep retainedRecordedKet nativeMarkedSecondLinear

/-- Both original reconstructed modes keep the raw first reply
alongside the exact newly reconstructed private label and live ket. -/
noncomputable def nativeSourceReconstructedBranches {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest) (question : Question 9)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth m))
    (ψ : QState m) : NativeSourceReservedBranches m (SourceRecord S κ L first × Qubits 9) where
  record r :=
    let p := nativeSourceOriginalPacket S κ L first question r.1
    (p.1,p.2,r.2)
  state r := nativeSourceReconstructedBeforeKet S κ L first next anchor axes decode pair z tail r.1 r.2 ψ

theorem nativeSourceReconstructedBranches_paths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,true),pair) z
    let word := reconstructionCircuit (retainedLabelLayout (nativeSourceWidth n k)) axes
    let T := nativeSourceReconstructedBranches S κ L first next anchor axes (preparationQuestion 9 axes) decode pair z word ψ
    K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history := by
  intro choose K word T
  unfold NativeSourceReservedBranches.paths
  rw [Fintype.sum_prod_type]
  simpa only [T,nativeSourceReconstructedBranches,nativeSourceReconstructedBeforeKet] using
    nativeSourceReconstructedPhaseKet_single k S κ L first next choose pair z history ψ

/-- The physical reconstructed preparation and its original reserved
response produce the complete density on the reconstructed labels. -/
theorem nativeSourceReconstructedPhase_paths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,true),pair) z
    let word := reconstructionCircuit (retainedLabelLayout (nativeSourceWidth n k)) axes
    let T := nativeSourceReconstructedBranches S κ L first next anchor axes (preparationQuestion 9 axes) decode pair z word ψ
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      T.density Finset.univ next anchor (nativeSourceLabels history) := by
  intro choose K word T
  have hFirst : K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history :=
    nativeSourceReconstructedBranches_paths k S κ L first next anchor axes reference decode pair z history ψ
  exact (congrArg (fun x => nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor x)) hFirst).trans
    (T.read_paths k Finset.univ next anchor history)

/-- Both the original paths and the fixed-cipher representation
retain the same original reconstructed label sectors. -/
theorem nativeSourceReconstructedBranches_density_eq {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (question : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth (nativeSourceWidth n k))) (labels : List (Qubits 9))
    (ψ : QState (nativeSourceWidth n k)) :
    let T := nativeSourceReconstructedBranches S κ L first next anchor axes question decode pair z tail ψ
    T.density Finset.univ next anchor labels =
      nativeSourceReconstructedPhaseLabelDensity k S κ L first next anchor axes decode pair z tail labels ψ := by
  intro T
  ext label x y
  simp only [NativeSourceReservedBranches.density,nativeSourceReconstructedPhaseLabelDensity,Finsupp.finsetSum_apply,
    Matrix.sum_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [T,nativeSourceReconstructedBranches,nativeSourceReconstructedPhaseOutput]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceRetainedGroupedCut


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- The original physical challenge can finish using the grouped effect
on exactly the local raw records produced by its circuit. -/
theorem nativeSourceRetainedGroupedCut_labels_onRecords {N n m p r : ℕ}
    (S : QFHEScheme) (κ L : ℕ) (q : Question 9) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ j : Fin N, NativeSourceLoggedCall (live j.val) (live (j.val+1)) (width j))
    (cut : Fin N) (U : Str → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (width cut))
    (charts : ∀ j, Fin (live j) ↪ Fin m)
    (hCharts : ∀ j, (T j).call.input.trans (charts (j.val+1)) = charts j.val)
    (early : ∀ j : Fin cut.val, Fin (live ((Fin.castLE cut.isLt.le j).val+1)) ↪ Fin n)
    (chart : Fin (regularTagWidth n) ↪ Fin m)
    (hEarly : ∀ j, (early j).trans ((regularTagInputWire n).trans chart) =
      charts ((Fin.castLE cut.isLt.le j).val+1))
    (hSeed : ∀ msg, (U msg).call.seed = (T cut).call.seed)
    (hInput : ∀ msg, (U msg).call.input = (T cut).call.input)
    (hPorts : ∀ msg, (U msg).ports = (T cut).ports) (hChecks : ∀ msg, (U msg).tests = (T cut).tests)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (word : PublicSourceResidualWord)
    (core : Fin r ↪ Fin (live N)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun j => (T j).call.seed)
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    let late (j : ℕ) := (charts j).trans (coreWire m p)
    let source := core.trans (charts N)
    let main := chart.trans (coreWire m p)
    let calls (msg : Str) := Function.update T cut (U msg)
    ∀ (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
      (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
      (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (terminal : List (Fin p × Bool))
      (E : List (Qubits 9) → Matrix (Qubits r) (Qubits r) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (msg : Str) (record : Qubits tape),
        (∀ i, ∃ raw : (calls msg i).call.Report, record ∘ slot i = (calls msg i).call.record raw) →
        ∀ φ : QState r, (∑ y : Qubits p, if terminal.all (fun t => y t.1 == t.2) then
          ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) =
          (quad (E (read N record)) φ).re) →
      (∀ j, firstRaw j ∈ Set.range (slot cut)) → (∀ j, a (firstRaw j) = false) →
      (∀ j, firstRaw j ∉ Set.range answer) → (∀ j, firstRaw j ∉ Set.range secondRaw) →
      (∀ msg, ((U msg).call.placed (late (cut.val+1)) (slot cut)).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement main tape)
          (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw)) →
      let e := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
        (nativeSourceTerminalOrder m tape p).toEmbedding
      let ending := nativeSourceOrderedCopiedTerminal source place W
      let checks := (List.ofFn fun j => (T j).placedTests (m+p) (slot j)).flatten ++ terminal.map (fun t => (e t.1,t.2))
      let stages := List.ofFn fun j => (T j).call.placed (late (j.val+1)) (slot j)
      let prep := nativeSourceTapeOrderedPrefix (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) slot cut early a
      let tail := (stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ ending
      let experiment := nativeSourceRetainedCutExperiment main first next prep anchor axes firstRaw answer secondRaw tail checks
      experiment.value S κ L word q =
        ∑ b : RSPAttemptCipherCoins S κ L,
          let keys := S.gen κ L (List.ofFn b.1)
          let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn b.2)]
          nativeSourceCipherWeight S κ L * finish (
            dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
              (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
              (fun i => (Function.update T cut (U msg) i).labelStep)) := by
  intro tape slot a read late source main calls firstRaw answer secondRaw place W terminal E finish hFinish hEffect
    hRaw hBlank hAnswer hSecond hSelected e ending checks stages prep tail experiment
  have hEarlyPlaced (j : Fin cut.val) :
      (early j).trans ((regularTagInputWire n).trans main) = late ((Fin.castLE cut.isLt.le j).val+1) := by
    apply Function.Embedding.ext
    intro k
    exact congrArg (fun f : Fin (live ((Fin.castLE cut.isLt.le j).val+1)) ↪ Fin m => coreWire m p (f k)) (hEarly j)
  have hTape := nativeSourceOrderedCopiedTerminal_preserves source place W
  have hOrdered := nativeSourceRetainedCutExperiment_ordered_value S κ L q
    (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) cut early
    (fun j => late j.val) main hEarlyPlaced (fun msg => (U msg).call) hSeed first next anchor axes word
    firstRaw answer secondRaw ending checks hRaw hBlank hAnswer hSecond hTape hSelected
  let steps (msg : Str) := List.ofFn fun j => (calls msg j).call.placed (late (j.val+1)) (slot j)
  let seed (msg : Str) := nativeSourceTapeSeed width (fun j => (calls msg j).call.seed)
  let C (msg : Str) := nativeSourceTapeInitialize (seed msg) ++ ((steps msg).flatMap NativeSourceRecordedStage.circuit ++ ending)
  have hTapeValue : experiment.value S κ L word q = nativeSourceFixedCutValue S κ L q C checks := by
    refine hOrdered.trans (nativeSourceFixedCutValue_congr S κ L q _ C checks fun msg => ?_)
    have hCall (j : Fin N) : (Function.update (fun j => (T j).call) cut (U msg).call) j = (calls msg j).call := by
      by_cases hj : j = cut
      · subst j
        simp only [calls,Function.update_self]
      · simp only [calls,Function.update_of_ne hj]
    simp only [C,seed,steps,hCall,slot,Fin.val_succ]
  exact hTapeValue.trans (nativeSourceFixedCipherTerminal_labels_onRecords S κ L q live width T cut U charts hCharts
    hInput hPorts hChecks core place W terminal E finish hFinish hEffect)

/-- The selected retained challenge runs inside the ordered source
circuit and is measured by the original grouped terminal, with the
rest of the source advice fixed. -/
theorem nativeSourceRetainedGroupedCut_labels {N n m p r : ℕ}
    (S : QFHEScheme) (κ L : ℕ) (q : Question 9) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ j : Fin N, NativeSourceLoggedCall (live j.val) (live (j.val+1)) (width j))
    (cut : Fin N) (U : Str → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (width cut))
    (charts : ∀ j, Fin (live j) ↪ Fin m)
    (hCharts : ∀ j, (T j).call.input.trans (charts (j.val+1)) = charts j.val)
    (early : ∀ j : Fin cut.val, Fin (live ((Fin.castLE cut.isLt.le j).val+1)) ↪ Fin n)
    (chart : Fin (regularTagWidth n) ↪ Fin m)
    (hEarly : ∀ j, (early j).trans ((regularTagInputWire n).trans chart) =
      charts ((Fin.castLE cut.isLt.le j).val+1))
    (hSeed : ∀ msg, (U msg).call.seed = (T cut).call.seed)
    (hInput : ∀ msg, (U msg).call.input = (T cut).call.input)
    (hPorts : ∀ msg, (U msg).ports = (T cut).ports) (hChecks : ∀ msg, (U msg).tests = (T cut).tests)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (word : PublicSourceResidualWord)
    (core : Fin r ↪ Fin (live N)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun j => (T j).call.seed)
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    let late (j : ℕ) := (charts j).trans (coreWire m p)
    let source := core.trans (charts N)
    let main := chart.trans (coreWire m p)
    ∀ (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
      (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
      (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (terminal : List (Fin p × Bool))
      (E : List (Qubits 9) → Matrix (Qubits r) (Qubits r) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (record : Qubits tape) (φ : QState r),
        (∑ y : Qubits p, if terminal.all (fun t => y t.1 == t.2) then
          ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) =
          (quad (E (read N record)) φ).re) →
      (∀ j, firstRaw j ∈ Set.range (slot cut)) → (∀ j, a (firstRaw j) = false) →
      (∀ j, firstRaw j ∉ Set.range answer) → (∀ j, firstRaw j ∉ Set.range secondRaw) →
      (∀ msg, ((U msg).call.placed (late (cut.val+1)) (slot cut)).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement main tape)
          (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw)) →
      let e := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
        (nativeSourceTerminalOrder m tape p).toEmbedding
      let ending := nativeSourceOrderedCopiedTerminal source place W
      let checks := (List.ofFn fun j => (T j).placedTests (m+p) (slot j)).flatten ++ terminal.map (fun t => (e t.1,t.2))
      let stages := List.ofFn fun j => (T j).call.placed (late (j.val+1)) (slot j)
      let prep := nativeSourceTapeOrderedPrefix (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) slot cut early a
      let tail := (stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ ending
      let experiment := nativeSourceRetainedCutExperiment main first next prep anchor axes firstRaw answer secondRaw tail checks
      experiment.value S κ L word q =
        ∑ b : RSPAttemptCipherCoins S κ L,
          let keys := S.gen κ L (List.ofFn b.1)
          let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn b.2)]
          nativeSourceCipherWeight S κ L * finish (
            dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
              (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
              (fun i => (Function.update T cut (U msg) i).labelStep)) := by
  intro tape slot a read late source main firstRaw answer secondRaw place W terminal E finish hFinish hEffect
  exact nativeSourceRetainedGroupedCut_labels_onRecords S κ L q live width T cut U charts hCharts
    early chart hEarly hSeed hInput hPorts hChecks first next anchor axes word core
    firstRaw answer secondRaw place W terminal E finish hFinish (fun _ record _ φ => hEffect record φ)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSelectedPlacement


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The selected word of the comparator occupies the actual retained
tag slice and both original raw response slices at the source clock. -/
theorem nativeSourceSelectedWord_clockPlacement (n : ℕ) (windows : RSPKeepWindows)
    (i : Fin windows.tagged.length) (h : (windows.tagged.get i).2 = true)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank windows i.val)))
    (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth (nativeSourceWidth n (nativeSourceAttemptRank windows i.val))))
    (work total : ℕ) :
    let hRank : nativeSourceAttemptRank windows i.val+1 = nativeSourceAttemptRank windows (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let T := nativeSourceRetainedWordLoggedCall first next msg anchor word work
    let U := T.withOutputWidth (congrArg (nativeSourceWidth n) hRank)
    let finalChart := nativeSourceAttemptChart n windows (i.val+1)
    let chart := (finCongr (congrArg (nativeSourceWidth n) hRank)).toEmbedding.trans finalChart
    ∀ slot : Fin (nativeSourceAttemptTapeWidth r s work) ↪ Fin total,
      (U.call.placed finalChart slot).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement chart total)
          (nativeSourceTapeFixedRetainedWord first next msg anchor word
            ((nativeSourceAttemptFirstRaw r s work).trans slot) ((nativeSourceAttemptAnswer r s work).trans slot)
            ((nativeSourceAttemptSecondRaw r s work).trans slot)) := by
  intro hRank r s T U finalChart chart slot
  change ((T.withOutputWidth _).call.placed finalChart slot).circuit = _
  rw [NativeSourceLoggedCall.withOutputWidth_placed]
  exact nativeSourceRetainedWordLoggedCall_placed first next msg anchor word work chart slot

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceCanonicalBell


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Compile the original score and Bell guard on a finite alphabet,
uniformly in the protected readout ports and the clipped raw reply. -/
theorem nativeSourceLoggedBellGuard_finiteMachine :
    ∃ f : Str → Str, ∃ M : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∃ _ : ∀ j, Fintype (M.tm.Γ j),
      ∀ {tape : ℕ} (C₀ d K side N : ℕ) [NeZero side] (request : ℕ → RSPAttemptRequest)
        (label : ℕ → Fin 9 → Fin tape) (raw : Template tape) (a : Qubits tape),
        let log := nativeSourceProtectedLog K N request (fun i j => a (label i j))
        let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request label raw
        f (instantiate a w) = unary (rspAttemptChecks C₀ d K log && rspTagReplyAccepted side log (instantiate a raw)).toNat := by
  obtain ⟨f,M,h⟩ := nativeSourceLoggedBellGuardTemplate_machine
  exact ⟨f,FiniteStackAlphabet.normalize M,FiniteStackAlphabet.normalizeAlphabet M,h⟩

private def cvqcPrivate6_nativeSourceBellProgramLayout (input work : ℕ) : ProgramLayout (input+work) input work where
  source := coreWire input work
  work := packetWire input work
  disjoint i j h := by
    have hVal := congrArg Fin.val h
    change i.val = input+j.val at hVal
    omega

/-- The canonical Bell block preserves every protected source row,
keeps the literal raw Bell reply, and computes the exact original
combined score and Bell decision before the later native suffix. -/
theorem nativeSourceCanonicalBell_run {n size : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (C₀ d K side N bound : ℕ) [NeZero side] (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Fin 9 → Fin size) (s : RoundStep n) (msg : Str) (budget : ℕ)
    (hFormat : ∀ {input : ℕ} (ports : ℕ → Fin 9 → Fin input) (raw : Template input) (a : Qubits input),
      let log := nativeSourceProtectedLog K N request (fun i j => a (ports i j))
      let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request ports raw
      f (instantiate a w) = unary (rspAttemptChecks C₀ d K log && rspTagReplyAccepted side log (instantiate a raw)).toNat) :
    let r := s.outW.length
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let tape := size+r+work
    let L := cvqcPrivate6_nativeSourceBellProgramLayout (size+r) work
    let source := (coreWire size r).trans L.source
    let bell := packetWire size r
    let dst := bell.trans L.source
    let ports := fun i j => coreWire size r (label i j)
    let raw := nativeSourceBellRawTemplate bell bound
    let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request ports raw
    w.length ≤ budget →
    ∃ ok : Fin tape, let C := nativeSourceFixedReply s msg dst ++ Steane.embedCircuit (packetWire n tape) (programCircuit M cap time L w)
      ∀ record : Qubits size,
        let a := Steane.replaceBits source (fun _ => false) record
        let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
        let pass (u : Qubits r) := rspAttemptChecks C₀ d K log && rspTagReplyAccepted side log ((List.ofFn u).take bound)
        ∃ write : Qubits r → Qubits tape, Function.Injective write ∧
          (∀ u, write u ∘ dst = u ∧ write u ∘ source = record ∧ write u ok = pass u) ∧
          ∀ ψ : QState n, runLayered C (withPacket ψ a) =
            ∑ u : Qubits r, withPacket (response (some s) msg ψ u) (write u) := by
  intro r time cap work tape L source bell dst ports raw w hBudget
  have hGuard := nativeSourceFormatterCapacity_guard M w hBudget
  have hPos : 0 < cap := lt_of_lt_of_le (by decide : 0 < 36) hGuard.2.2
  let ok := AdaptiveTapeSchedule.terminalAnswer M cap time L hPos
  refine ⟨ok,?_⟩
  intro C record a log pass
  have hSourceBell (i : Fin size) (j : Fin r) : source i ≠ dst j := by
    intro h
    have hVal := congrArg Fin.val (L.source.injective h)
    change i.val = size+j.val at hVal
    omega
  have hRaw : ∀ j, a (dst j) = false :=
    fun j => Steane.replaceBits_outside source _ record _ (fun ⟨i,h⟩ => hSourceBell i j h)
  have hWork : ∀ j, a (L.work j) = false :=
    fun j => Steane.replaceBits_outside source _ record _ (fun ⟨i,h⟩ => L.disjoint (coreWire size r i) j h)
  have hDst : ∀ j, dst j ∉ Set.range L.work := fun j ⟨i,h⟩ => L.disjoint (bell j) i h.symm
  have hFresh : ∀ j, L.work j ∉ Set.range dst := fun j ⟨i,h⟩ => L.disjoint (bell i) j h
  have hLabel : ∀ i j, L.source (ports i j) ∉ Set.range dst :=
    fun i j ⟨k,h⟩ => hSourceBell (label i j) k h.symm
  have hTemplate (u : Qubits r) : instantiate (Steane.replaceBits dst a u ∘ L.source) raw = (List.ofFn u).take bound :=
    nativeSourceBellRawTemplate_value L.source bell bound a u
  obtain ⟨write,hRead,hKeeps,hReplay⟩ := nativeSourceTapeBellFinish_run M L C₀ d K side N bound request
    ports s msg dst raw a hPos hRaw hWork hDst hFresh hLabel hGuard.1 hGuard.2.1 hTemplate (hFormat ports raw)
  have hLog : (fun i j => a (L.source (ports i j))) = fun i j => record (label i j) := by
    funext i j
    exact Steane.replaceBits_inside source _ record (label i j)
  have hInjective : Function.Injective write := by
    intro u v h
    exact ((hRead u).1).symm.trans ((congrArg (fun x => x ∘ dst) h).trans (hRead v).1)
  refine ⟨write,hInjective,fun u => ⟨(hRead u).1,?_,?_⟩,hReplay⟩
  · funext i
    exact (hKeeps u (source i) (fun ⟨j,h⟩ => L.disjoint (coreWire size r i) j h.symm)
      (fun ⟨j,h⟩ => hSourceBell i j h.symm)).trans (Steane.replaceBits_inside source _ record i)
  · simpa only [hLog,log,pass,ok] using (hRead u).2

/-- Compile the literal original Bell reply, its score guard, and the
protected reply readout with a common polynomial resource bound. -/
theorem nativeSourceCanonicalBell_placedCircuit :
    ∃ wires gates : Polynomial ℕ, ∀ {n size : ℕ}
      (C₀ d K side N bound : ℕ) [NeZero side] (request : ℕ → RSPAttemptRequest)
      (label : ℕ → Fin 9 → Fin size) (s : RoundStep n) (msg : Str) (budget : ℕ),
      let raw := nativeSourceBellRawTemplate (packetWire size s.outW.length) bound
      let w := nativeSourceLoggedBellGuardTemplate C₀ d K side N request
        (fun i j => coreWire size s.outW.length (label i j)) raw
      w.length ≤ budget → size+s.outW.length ≤ budget →
      n+numInstr s.circ+s.outW.length ≤ budget →
      ∃ tape, ∃ B : Layered (n+tape), ∃ source : Fin size ↪ Fin tape,
        ∃ dst : Fin s.outW.length ↪ Fin tape, ∃ ok : Fin tape,
        tape ≤ wires.eval budget ∧ numInstr B ≤ gates.eval budget ∧ (∀ l ∈ B, LayerOk l) ∧
        ∀ record : Qubits size,
          let a := Steane.replaceBits source (fun _ => false) record
          let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
          let pass (u : Qubits s.outW.length) := rspAttemptChecks C₀ d K log &&
            rspTagReplyAccepted side log ((List.ofFn u).take bound)
          ∃ write : Qubits s.outW.length → Qubits tape, Function.Injective write ∧
            (∀ u, write u ∘ dst = u ∧ write u ∘ source = record ∧ write u ok = pass u) ∧
            ∀ ψ : QState n, runLayered B (withPacket ψ a) =
              ∑ u : Qubits s.outW.length, withPacket (response (some s) msg ψ u) (write u) := by
  obtain ⟨f,M,hAlphabet,hFormat⟩ := nativeSourceLoggedBellGuard_finiteMachine
  let _ : ∀ j, Fintype (M.tm.Γ j) := hAlphabet
  obtain ⟨W,G,hPadded⟩ := Padded.boundedCircuit_polynomials M
  obtain ⟨C,hCap⟩ := nativeSourceFormatterCapacity_polynomial M
  let X : Polynomial ℕ := Polynomial.X
  let largest := C+M.time
  refine ⟨X+W.comp largest,X+4*C+G.comp largest,?_⟩
  intro n size C₀ d K side N bound hSide request label s msg budget raw w hW hSize hReply
  let r := s.outW.length
  let time := M.time.eval budget
  let cap := nativeSourceFormatterCapacity M budget
  let work := Padded.width M.toTM2ComputableAux cap time
  let tape := size+r+work
  let L := cvqcPrivate6_nativeSourceBellProgramLayout (size+r) work
  let source := (coreWire size r).trans L.source
  let dst := (packetWire size r).trans L.source
  let program := programCircuit M cap time L w
  let B := nativeSourceFixedReply s msg dst ++ Steane.embedCircuit (packetWire n tape) program
  obtain ⟨ok,hReplay⟩ := nativeSourceCanonicalBell_run M C₀ d K side N bound request label s msg budget
    (fun ports raw a => hFormat C₀ d K side N request ports raw a) hW
  have hLargest : largest.eval budget = cap+time := by
    simp only [largest,Polynomial.eval_add,cap,time,hCap]
  obtain ⟨hWork,hGates⟩ := hPadded (largest.eval budget) cap time
    (by rw [hLargest]; omega) (by rw [hLargest]; omega)
  refine ⟨tape,B,source,dst,ok,?_,?_,?_,hReplay⟩
  · simp only [tape,X,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_comp]
    exact Nat.add_le_add hSize hWork
  · have hAppend (U V : Layered (n+tape)) : numInstr (U++V) = numInstr U+numInstr V := by
      simp [numInstr]
    dsimp only [B]
    rw [hAppend,NativeRoutedLookup.embedCircuit_numInstr]
    simp only [X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_comp,Polynomial.eval_ofNat]
    have hProgram := programCircuit_numInstr_le M cap time L w
    have hStep := (nativeSourceFixedReply_size s msg dst).trans hReply
    rw [← hCap budget]
    change numInstr (nativeSourceFixedReply s msg dst)+numInstr program ≤
      budget+4*cap+G.eval (largest.eval budget)
    change numInstr program ≤ 4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time) at hProgram
    omega
  · intro layer h
    rcases List.mem_append.mp h with h | h
    · exact nativeSourceFixedReply_valid s msg dst layer h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (programCircuit_valid M cap time L w) layer h

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceCanonicalSavedPhase


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeSourceSavedPhaseKet nativeMarkedSecondLinear nativeSourcePhaseBranchKet

private theorem cvqcPrivate7_nativeSourceSavedLabel_ports {tape s : ℕ} (payload : Fin 36 ↪ Fin tape)
    (second : Fin s ↪ Fin tape) (base : Qubits tape) (raw : Qubits s) (row : DefectSetting)
    (hPayload : base ∘ payload = markedDefectPayloadBits row)
    (hOff : ∀ j, payload j ∉ Set.range second) :
    Steane.replaceBits second base raw ∘ (nativeSourceDecodedLabelPorts.trans payload) = row.2 := by
  funext j
  let i := markedDefectPayloadIndex (.inr j)
  change Steane.replaceBits second base raw (payload i) = row.2 j
  rw [Steane.replaceBits_outside second base raw (payload i) (hOff i)]
  have h := congrFun hPayload i
  simpa only [i,markedDefectPayloadBits,Equiv.symm_apply_apply,defectRecordBit,Function.comp_apply] using h

private theorem cvqcPrivate7_nativeSourceReady_saved {W A S B F : Prop} (h : W ∧ A ∧ S ∧ B ∧ F) : W ∧ A ∧ S ∧ F :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩

/-- The saved phase's original decoded label stays on the private
formatter ports read by the same final verifier. -/
theorem nativeSourceCanonicalSavedCall {n κ level bits cap t : ℕ} {S : QFHEScheme} {f : Str → Str}
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (coins : RSPAttemptCoins S κ level bits) (code : Str) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hFit : 36 ≤ cap)
    (hDecode : ∀ {width : ℕ} (raw : Template width) (a : Qubits width),
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let packet := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code packet raw)) =
        markedDefectPayload (axes,markedDefectLabels
          (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (instantiate a raw)))) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let work := Padded.width M.toTM2ComputableAux cap t
    let w := nativeSourceCanonicalDiagnosisTemplate r s axes coins code
    let L := nativeSourceAttemptProgramLayout r s work
    let a := nativeSourceAttemptSeed r s work
    let old u := preparationBits (oldSourceLabel S κ level first axes (sourceFirstDecoder code) (coins.keygen,coins.encrypt,u))
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap →
    ∃ (T : NativeSourceLoggedCall n (regularTagWidth n) (nativeSourceAttemptTapeWidth r s work+2))
      (e : (Qubits r × Unit × Qubits next.outW.length) ≃ T.call.Report),
      T.call.input = regularTagInputWire n ∧ T.call.seed = nativeSourcePhaseBlock a (fun _ => false) ∧
      T.tests.length = 2 ∧
      (∃ hActive hScratch hApart,
        let d := nativeSourceTapeDiagnosisLayout n M L hFit (nativeSourceAttemptActive r s work)
          (nativeSourceAttemptScratch r s work) hActive hScratch hApart
        let layer := nativeSourceTapeDiagnosisCircuit M L w d next anchor pair z tail
        let second := nativeSourceFixedReply (reentryResponseStep next anchor []) [] (nativeSourceAttemptSecondRaw r s work)
        T.call.circuit = nativeSourceTapeFirstPhase first (rspAttemptFirstPacket (.prepare axes) coins)
          (nativeSourceAttemptFirstRaw r s work) layer ++
          Steane.embedCircuit (coreWire (regularTagWidth n+nativeSourceAttemptTapeWidth r s work) 2) second) ∧
      (∀ u, T.label (T.call.record (e u)) = old u.1) ∧
      ∀ u ψ, T.call.ket (e u) ψ = (Real.sqrt (nativeSourceCipherWeight S κ level) : ℂ)⁻¹ •
        nativeSourceSavedPhaseKet first next anchor axes (sourceFirstDecoder code) coins pair z tail u.1 u.2.2 ψ := by
  intro r s work w L a old hTime hCap
  let slices := nativeSourceAttemptSlices r s work
  let F := nativeSourceAttemptFirstRaw r s work
  let B := nativeSourceAttemptSecondRaw r s work
  let active := nativeSourceAttemptActive r s work
  let scratch := nativeSourceAttemptScratch r s work
  let ports := nativeSourceDecodedLabelPorts.trans (markedProgramRecordPorts M L hFit)
  have hActive : active ∉ Set.range L.work := nativeSourceTapeSlice_off slices (by decide : (3 : Fin 6) ≠ 5) _
  have hScratch : ∀ j, scratch j ∉ Set.range L.work := nativeSourceTapeSlice_off slices (by decide : (4 : Fin 6) ≠ 5)
  have hApart (j : Fin 42) : active ≠ scratch j := fun h =>
    nativeSourceTapeSlice_off slices (by decide : (3 : Fin 6) ≠ 4) _ ⟨j,h.symm⟩
  have hReady := nativeSourceCanonicalDiagnosis_ready first s work axes coins code f hDecode
  have hCompiler := nativeSourceTapeCompiledSavedPhase M L w hFit active scratch hActive hScratch hApart
    first next anchor axes (sourceFirstDecoder code) coins pair z tail F B a (nativeSourceAttemptSeed_blank r s work 0 (by decide))
    (nativeSourceTapeSlice_off slices (by decide : (0 : Fin 6) ≠ 5))
    (nativeSourceTapeSlice_off slices (by decide : (0 : Fin 6) ≠ 1))
    (nativeSourceTapeSlice_off slices (by decide : (1 : Fin 6) ≠ 5)) hTime hCap
    (fun u => cvqcPrivate7_nativeSourceReady_saved (hReady u))
  obtain ⟨record,T,e,_,hPayload,hCircuit,hInput,hSeed,hGuard,hRaw,hKet⟩ := hCompiler
  refine ⟨NativeSourceLoggedCall.phase T ports hGuard,e,hInput,hSeed,rfl,⟨hActive,hScratch,hApart,hCircuit⟩,?_,hKet⟩
  intro u
  change (NativeSourceLoggedCall.phase T ports hGuard).label (T.record (e u)) = old u.1
  rw [NativeSourceLoggedCall.phase_label T ports hGuard _ _ (hRaw u)]
  apply cvqcPrivate7_nativeSourceSavedLabel_ports (markedProgramRecordPorts M L hFit) B (record u.1)
    (reentryResponseReport next anchor [] u.2.2) (axes,old u.1) (hPayload u.1)
  intro j
  have hPort : markedProgramRecordPorts M L hFit j ∈ Set.range L.work := ⟨_,rfl⟩
  have hOff : markedProgramRecordPorts M L hFit j ∉ Set.range B := by
    rintro ⟨k,hk⟩
    exact nativeSourceTapeSlice_off slices (by decide : (1 : Fin 6) ≠ 5) k (hk.symm ▸ hPort)
  exact hOff

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceChallengeAdvice


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The literal selected slot draws only its genuine challenge
ciphertext. Every other slot retains its own original private advice,
including the mode's independent twirl and axis coins. -/
def NativeSourceChallengeAdvice {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (i : Fin N) : Type :=
  if i = selected then RSPAttemptCipherCoins S κ L else NativeSourceAttemptAdvice S κ L (mode i)

instance nativeSourceChallengeAdvice_fintype {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (i : Fin N) :
    Fintype (NativeSourceChallengeAdvice S κ L selected mode i) := by
  unfold NativeSourceChallengeAdvice
  split
  · exact inferInstance
  · exact inferInstance

noncomputable def nativeSourceChallengeAdviceWeight {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (i : Fin N) :
    NativeSourceChallengeAdvice S κ L selected mode i → ℝ :=
  if i = selected then fun _ => nativeSourceCipherWeight S κ L else fun _ => nativeSourceAttemptAdviceWeight S κ L (mode i)

/-- Recover the original cryptographic seeds from a slot's private
advice without reading any twirl or forced-axis sample. -/
def nativeSourceAttemptCipherAdvice (S : QFHEScheme) (κ L : ℕ) :
    (mode : Option SourcePhysicalPhaseMode) → NativeSourceAttemptAdvice S κ L mode → RSPAttemptCipherCoins S κ L
  | none, a => a
  | some _, a => a.1

/-- Freeze the source controller's private test keys and full setup.
The selected slot is a preparation, so its dummy cipher is used only
to totalize the fixed controller input. -/
def nativeSourceUnchallengedCiphers {N : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (rest : NativeSourceUnchallengedAdvice S κ L selected mode) (dummy : RSPAttemptCipherCoins S κ L) :
    Fin N → RSPAttemptCipherCoins S κ L :=
  fun i => if h : i = selected then dummy else nativeSourceAttemptCipherAdvice S κ L (mode i) (rest ⟨i,h⟩)

theorem nativeSourceChallengeAdvice_selected_sum {N : ℕ} {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (value : NativeSourceChallengeAdvice S κ L selected mode selected → V) :
    let e : NativeSourceChallengeAdvice S κ L selected mode selected ≃ RSPAttemptCipherCoins S κ L :=
      Equiv.cast (if_pos rfl)
    (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode selected a • value a) =
      ∑ c : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L • value (e.symm c) := by
  intro e
  rw [← e.symm.sum_comp]
  simp only [nativeSourceChallengeAdviceWeight,if_true]

theorem nativeSourceChallengeAdvice_other_sum {N : ℕ} {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (i : Fin N) (h : i ≠ selected) (value : NativeSourceChallengeAdvice S κ L selected mode i → V) :
    let e : NativeSourceChallengeAdvice S κ L selected mode i ≃ NativeSourceAttemptAdvice S κ L (mode i) :=
      Equiv.cast (if_neg h)
    (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode i a • value a) =
      ∑ a : NativeSourceAttemptAdvice S κ L (mode i),
        nativeSourceAttemptAdviceWeight S κ L (mode i) • value (e.symm a) := by
  intro e
  rw [← e.symm.sum_comp]
  simp only [nativeSourceChallengeAdviceWeight,if_neg h]

theorem nativeSourceChallengeAdviceWeight_sum {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (i : Fin N) :
    (∑ a : NativeSourceChallengeAdvice S κ L selected mode i, nativeSourceChallengeAdviceWeight S κ L selected mode i a) = 1 := by
  by_cases h : i = selected
  · let e : NativeSourceChallengeAdvice S κ L selected mode i ≃ RSPAttemptCipherCoins S κ L :=
      Equiv.cast (by unfold NativeSourceChallengeAdvice; rw [if_pos h])
    rw [← e.symm.sum_comp]
    simpa only [nativeSourceChallengeAdviceWeight,if_pos h] using nativeSourceCipherWeight_sum S κ L
  · let e : NativeSourceChallengeAdvice S κ L selected mode i ≃ NativeSourceAttemptAdvice S κ L (mode i) :=
      Equiv.cast (by unfold NativeSourceChallengeAdvice; rw [if_neg h])
    rw [← e.symm.sum_comp]
    simpa only [nativeSourceChallengeAdviceWeight,if_neg h] using nativeSourceAttemptAdviceWeight_sum S κ L (mode i)

/-- The genuine selected draw and the original unchallenged advice
are exactly the original literal slots, with a shared selected slot
rather than any additional ciphertext choice. -/
noncomputable def nativeSourceChallengeAdviceEquiv {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) :
    (∀ i, NativeSourceChallengeAdvice S κ L selected mode i) ≃
      (NativeSourceUnchallengedAdvice S κ L selected mode × RSPAttemptCipherCoins S κ L) :=
  (nativeSourceSeparateSelectedChoice selected (NativeSourceChallengeAdvice S κ L selected mode)).trans
    ((Equiv.piCongrRight fun j : {j : Fin N // j ≠ selected} =>
      Equiv.cast (by
        show NativeSourceChallengeAdvice S κ L selected mode j.val = NativeSourceAttemptAdvice S κ L (mode j.val)
        unfold NativeSourceChallengeAdvice
        rw [if_neg j.property])).prodCongr
      (Equiv.cast (if_pos rfl : NativeSourceChallengeAdvice S κ L selected mode selected = RSPAttemptCipherCoins S κ L)))

/-- Averaging over the original literal clock puts the selected
ciphertext inside its fixed-advice Born experiment. -/
theorem nativeSourceChallengeAdvice_split {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (value : (∀ i, NativeSourceChallengeAdvice S κ L selected mode i) → ℝ) :
    let e := nativeSourceChallengeAdviceEquiv S κ L selected mode
    (∑ a : ∀ i, NativeSourceChallengeAdvice S κ L selected mode i,
      (∏ i, nativeSourceChallengeAdviceWeight S κ L selected mode i (a i)) * value a) =
        ∑ rest : NativeSourceUnchallengedAdvice S κ L selected mode,
          nativeSourceUnchallengedAdviceWeight S κ L selected mode *
            ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L * value (e.symm (rest,cipher)) := by
  intro e
  rw [nativeSourceSelectedAdviceAverage_split selected (NativeSourceChallengeAdvice S κ L selected mode)
    (nativeSourceChallengeAdviceWeight S κ L selected mode) value]
  let X (i : Fin N) := NativeSourceChallengeAdvice S κ L selected mode i
  let eRest : (∀ j : {j : Fin N // j ≠ selected}, X j.val) ≃ NativeSourceUnchallengedAdvice S κ L selected mode :=
    Equiv.piCongrRight fun j => Equiv.cast
      (if_neg j.property : NativeSourceChallengeAdvice S κ L selected mode j.val = NativeSourceAttemptAdvice S κ L (mode j.val))
  let eSelected : X selected ≃ RSPAttemptCipherCoins S κ L := Equiv.cast
    (if_pos rfl : NativeSourceChallengeAdvice S κ L selected mode selected = RSPAttemptCipherCoins S κ L)
  let F (a : ∀ j : {j : Fin N // j ≠ selected}, X j.val) :=
    (∏ i : {j : Fin N // j ≠ selected}, nativeSourceChallengeAdviceWeight S κ L selected mode i.val (a i)) *
      ∑ b : X selected, nativeSourceChallengeAdviceWeight S κ L selected mode selected b *
        value ((nativeSourceSeparateSelectedChoice selected X).symm (a,b))
  change (∑ a, F a) = _
  rw [← eRest.symm.sum_comp F]
  refine Finset.sum_congr rfl fun rest _ => ?_
  have hRest : (∏ j : {j : Fin N // j ≠ selected}, nativeSourceChallengeAdviceWeight S κ L selected mode j.val (eRest.symm rest j)) =
      nativeSourceUnchallengedAdviceWeight S κ L selected mode := by
    unfold nativeSourceUnchallengedAdviceWeight
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [nativeSourceChallengeAdviceWeight,if_neg j.property]
  unfold F
  rw [hRest]
  apply congrArg (fun z => nativeSourceUnchallengedAdviceWeight S κ L selected mode * z)
  rw [← eSelected.symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [nativeSourceChallengeAdviceWeight]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceChallengeSlot


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

namespace NativeSourceLoggedCall

/-- Reindex the same native local call over an equal allocated tape width. -/
def withTapeWidth {n m tape tape' : ℕ} (T : NativeSourceLoggedCall n m tape) (h : tape = tape') :
    NativeSourceLoggedCall n m tape' := h ▸ T

theorem withTapeWidth_static {n m tape tape' : ℕ} (T : NativeSourceLoggedCall n m tape) (h : tape = tape') :
    let moved := T.withTapeWidth h
    let addr := (finCongr h).toEmbedding
    moved.call.seed ∘ addr = T.call.seed ∧ moved.call.input = T.call.input ∧
      moved.ports = addr ∘ T.ports ∧ moved.tests = T.tests.map (fun t => (addr t.1,t.2)) := by
  subst tape'
  refine ⟨rfl,rfl,rfl,?_⟩
  have hId (t : Fin tape × Bool) : ((finCongr (rfl : tape = tape)).toEmbedding t.1,t.2) = t := by
    cases t
    rfl
  simp only [withTapeWidth,hId]
  change T.tests = T.tests.map id
  rw [List.map_id]

theorem withTapeWidth_placed {n m final tape tape' total : ℕ} (T : NativeSourceLoggedCall n m tape)
    (h : tape = tape') (chart : Fin m ↪ Fin final) (slot : Fin tape' ↪ Fin total) :
    (T.withTapeWidth h).call.placed chart slot =
      T.call.placed chart ((finCongr h).toEmbedding.trans slot) := by
  subst tape'
  rfl

end NativeSourceLoggedCall

/-- Both the selected ciphertext and the signed word leave the
initial tape, quantum input placement and protected guards identical. -/
theorem nativeSourceRetainedWordLoggedCall_static_word {n : ℕ} (first next : RoundStep n)
    (left right : Str) (anchor : Fin 9) (a b : Layered (regularTagWidth n)) (work : ℕ) :
    let P := nativeSourceRetainedWordLoggedCall first next left anchor a work
    let Q := nativeSourceRetainedWordLoggedCall first next right anchor b work
    P.call.seed = Q.call.seed ∧ P.call.input = Q.call.input ∧ P.ports = Q.ports ∧ P.tests = Q.tests := by
  intro P Q
  let r := first.outW.length
  let s := (reentryResponseStep next anchor []).outW.length
  have hSeed (msg : Str) (word : Layered (regularTagWidth n)) :
      (nativeSourceRetainedWordLoggedCall first next msg anchor word work).call.seed =
        nativeSourceAttemptSeed r s work := rfl
  have hInput (msg : Str) (word : Layered (regularTagWidth n)) :
      (nativeSourceRetainedWordLoggedCall first next msg anchor word work).call.input = regularTagInputWire n := rfl
  have hPorts (msg : Str) (word : Layered (regularTagWidth n)) :
      (nativeSourceRetainedWordLoggedCall first next msg anchor word work).ports = nativeSourceAttemptAnswer r s work := rfl
  have hTests (msg : Str) (word : Layered (regularTagWidth n)) :
      (nativeSourceRetainedWordLoggedCall first next msg anchor word work).tests = [] := rfl
  exact ⟨(hSeed left a).trans (hSeed right b).symm,(hInput left a).trans (hInput right b).symm,
    (hPorts left a).trans (hPorts right b).symm,(hTests left a).trans (hTests right b).symm⟩

/-- Realize a fixed signed word at the original selected source slot,
with the actual live chart and its assigned tape size. -/
noncomputable def nativeSourceSelectedClockCall {n m tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (hLive : regularTagWidth n = m)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    NativeSourceLoggedCall n m tape :=
  ((nativeSourceRetainedWordLoggedCall first next message anchor word work).withOutputWidth hLive).withTapeWidth hTape

theorem nativeSourceSelectedClockCall_static {n m tape : ℕ} (first next : RoundStep n)
    (left right : Str) (anchor : Fin 9) (a b : Layered (regularTagWidth n)) (work : ℕ)
    (hLive : regularTagWidth n = m)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    let P := nativeSourceSelectedClockCall first next left anchor a work hLive hTape
    let Q := nativeSourceSelectedClockCall first next right anchor b work hLive hTape
    P.call.seed = Q.call.seed ∧ P.call.input = Q.call.input ∧ P.ports = Q.ports ∧ P.tests = Q.tests := by
  subst m tape
  exact nativeSourceRetainedWordLoggedCall_static_word first next left right anchor a b work

theorem nativeSourceSelectedClockCall_placed {n m tape final total : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (hLive : regularTagWidth n = m)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape)
    (chart : Fin m ↪ Fin final) (slot : Fin tape ↪ Fin total) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let F := nativeSourceAttemptFirstRaw r s work
    let L := nativeSourceAttemptAnswer r s work
    let R := nativeSourceAttemptSecondRaw r s work
    let place := (finCongr hTape).toEmbedding.trans slot
    let live := (finCongr hLive).toEmbedding.trans chart
    ((nativeSourceSelectedClockCall first next message anchor word work hLive hTape).call.placed chart slot).circuit =
      Steane.embedCircuit (sourceTapeChartPlacement live total)
        (nativeSourceTapeFixedRetainedWord first next message anchor word (F.trans place) (L.trans place) (R.trans place)) := by
  intro r s F L R place live
  unfold nativeSourceSelectedClockCall
  rw [NativeSourceLoggedCall.withTapeWidth_placed,NativeSourceLoggedCall.withOutputWidth_placed]
  exact nativeSourceRetainedWordLoggedCall_placed first next message anchor word work live place

theorem nativeSourceSelectedClockCall_seed {n m tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (hLive : regularTagWidth n = m)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    (nativeSourceSelectedClockCall first next message anchor word work hLive hTape).call.seed ∘ (finCongr hTape).toEmbedding =
      nativeSourceAttemptSeed first.outW.length (reentryResponseStep next anchor []).outW.length work := by
  subst m tape
  rfl

/-- The chosen stage keeps its raw reply distinct from the written
label and the reserved second reply. Its initial raw cells are zero. -/
theorem nativeSourceChallengeSlot_ready {n N : ℕ} (width : Fin N → ℕ) (cut : Fin N)
    (first next : RoundStep n) (anchor : Fin 9) (work : ℕ)
    (seed : ∀ i, Qubits (width i)) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    ∀ (hWidth : nativeSourceAttemptTapeWidth r s work = width cut),
      let addr := (finCongr hWidth).toEmbedding
      let slot := nativeSourceTapeSlice width cut
      let p := addr.trans slot
      let F := nativeSourceAttemptFirstRaw r s work
      let L := nativeSourceAttemptAnswer r s work
      let R := nativeSourceAttemptSecondRaw r s work
      seed cut ∘ addr = nativeSourceAttemptSeed r s work →
      (∀ j, (F.trans p) j ∈ Set.range slot) ∧
      (∀ j, nativeSourceTapeSeed width seed ((F.trans p) j) = false) ∧
      (∀ j, (F.trans p) j ∉ Set.range (L.trans p)) ∧
      (∀ j, (F.trans p) j ∉ Set.range (R.trans p)) := by
  intro r s hWidth addr slot p F L R hSeed
  refine ⟨fun j => ⟨addr (F j),rfl⟩,?_,?_,?_⟩
  · intro j
    have hTape := nativeSourceTapeSeed_slice width seed cut
    exact (congrFun hTape (addr (F j))).trans
      ((congrFun hSeed (F j)).trans (nativeSourceAttemptSeed_blank r s work 0 (by decide) j))
  · intro j
    rintro ⟨l,hl⟩
    exact nativeSourceTapeSlice_off (nativeSourceAttemptSlices r s work) (by decide : (0 : Fin 6) ≠ 2) j
      ⟨l,(p.injective hl)⟩
  · intro j
    rintro ⟨l,hl⟩
    exact nativeSourceTapeSlice_off (nativeSourceAttemptSlices r s work) (by decide : (0 : Fin 6) ≠ 1) j
      ⟨l,(p.injective hl)⟩

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceCutBudget


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- The complete fixed selected source circuit has polynomial size in
the original attempt count, physical workspace, original reply
sizes, and the largest single compiled program. -/
theorem nativeSourceRetainedCut_budget_polynomial :
    ∃ p : Polynomial ℕ, ∀ {N n final tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
      (slot : ∀ i, Fin (width i) ↪ Fin tape) (cut : Fin N)
      (early : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin n)
      (late : ∀ i : Fin (N+1), Fin (live i) ↪ Fin final)
      (chart : Fin (regularTagWidth n) ↪ Fin final) (a : Qubits tape)
      (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest)
      (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
      (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
      (terminal : Layered (final+tape)) (tests : List (Fin (final+tape) × Bool))
      (K C budget : ℕ) (word : PublicSourceResidualWord),
      let stage := reentryResponseStep next anchor []
      let prep := nativeSourceTapeOrderedPrefix live width T slot cut early a
      let ss := List.ofFn fun i => (T i).placed (late i.succ) (slot i)
      let tail := (ss.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ terminal
      let E := nativeSourceRetainedCutExperiment chart first next prep anchor axes firstRaw answer secondRaw tail tests
      (∀ i, numInstr (T i).circuit ≤ budget) →
      N ≤ budget → final+tape ≤ budget → tests.length ≤ budget →
      first.inW.length+numInstr first.circ+first.outW.length ≤ budget →
      numInstr (nativeMarkedExtraction next anchor)+regularTagWidth n+numInstr stage.circ+stage.outW.length ≤ budget →
      numInstr terminal ≤ budget → K ≤ budget → C ≤ budget →
      E.cost K C word ≤ p.eval budget := by
  obtain ⟨q,hQ⟩ := nativeSourceGuardedExperiment_cost_polynomial
  let X : Polynomial ℕ := Polynomial.X
  let poly := 2*X^2+7*X+49000
  refine ⟨q.comp poly,?_⟩
  intro N n final tape live width T slot cut early late chart a first next anchor axes firstRaw answer secondRaw terminal tests K C budget word
    stage prep ss tail E hLocal hN hArena hChecks hFirst hNext hFinish hK hC
  let b := poly.eval budget
  have hB : b = 2*budget^2+7*budget+49000 := by simp [b,poly,X]
  have hPrep₀ := nativeSourceOrderedPrefix_size_le live width T slot cut early a budget hLocal
  have hTail₀ := nativeSourceOrderedSuffix_size_le live width T slot cut late terminal budget hLocal
  have hPrep : numInstr prep ≤ budget+budget^2 := by
    have hCount := Nat.mul_le_mul_right budget (cut.isLt.le.trans hN)
    change numInstr prep ≤ tape+cut.val*budget at hPrep₀
    rw [pow_two]
    omega
  have hTail : numInstr tail ≤ budget^2+budget := by
    have hCount := Nat.mul_le_mul_right budget ((Nat.sub_le N (cut.val+1)).trans hN)
    change numInstr tail ≤ (N-(cut.val+1))*budget+numInstr terminal at hTail₀
    rw [pow_two]
    omega
  have hAfter := nativeSourceRetainedCutExperiment_body_size chart first next prep anchor axes firstRaw answer secondRaw tail tests word
  have hSize :
      E.ambient+E.tests.length+E.first.inW.length+E.first.outW.length+numInstr E.first.circ+
        numInstr E.prepare+numInstr (E.afterReply word) ≤ b := by
    unfold E nativeSourceRetainedCutExperiment
    dsimp only [placeSourceRound]
    simp only [List.length_map,NativeRoutedLookup.embedCircuit_numInstr]
    change numInstr (E.afterReply word) ≤ first.outW.length+numInstr (nativeMarkedExtraction next anchor)+48904+18+
      regularTagWidth n+numInstr stage.circ+stage.outW.length+numInstr tail at hAfter
    change final+tape+tests.length+first.inW.length+first.outW.length+numInstr first.circ+numInstr prep+
      numInstr (E.afterReply word) ≤ b
    rw [hB]
    omega
  have hCap : budget ≤ b := by rw [hB]; omega
  rw [Polynomial.eval_comp]
  exact hQ E K C b word hSize (hK.trans hCap) (hC.trans hCap)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceForcedPhasePaths


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhaseKetStep nativeSourcePhaseBranchKet nativeMarkedSecondLinear retainedRecordedKet

/-- A raw branch family can be averaged before applying the reserved
response because its surviving label density is linear in that
weighted family. -/
private theorem cvqcPrivate11_nativeSourceReservedBranches_weighted {n : ℕ} (k : ℕ) {A R : Type*} [Fintype A]
    (T : A → NativeSourceReservedBranches (nativeSourceWidth n k) R) (rows : Finset R)
    (next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (history : List NativeSourcePublicRecord)
    (weight : A → ℝ) :
    nativeSourceLabelKetDensity n (k+1)
      (nativeSourceSecondKetStep k next anchor (∑ a, weight a • (T a).paths k rows history)) =
      ∑ a, weight a • (T a).density rows next anchor (nativeSourceLabels history) := by
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun x => weight a • x) ((T a).read_paths k rows next anchor history)

/-- The actual forced-axis phase uses independent prefix-twirl and
axis advice before its original encrypted raw response. -/
theorem nativeSourceForcedBranches_paths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (i : Fin 19) (side : Bool) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((some i,side),pair) z
    let T (a : Qubits i.val × SourceAxisRequest) :=
      nativeSourceReconstructedBranches S κ L first next anchor (forcedSourceAxes i a.2) (forcedSourceQuestion i a.2)
        decode pair z (defectRecordedTail (nativeSourceWidth n k) axes i side a.1) ψ
    K (Finsupp.single (history,ψ) 1) =
      ∑ a : Qubits i.val × SourceAxisRequest,
        nativeSourceRetainedExtraWeight (.inr (((some i,side),pair),z)) • (T a).paths k Finset.univ history := by
  intro choose K T
  let w : ℝ := (1/2)^i.val
  let v : ℝ := (Fintype.card SourceAxisRequest : ℝ)⁻¹
  have hPhase := nativeSourceForcedPhaseKet_single k S κ L first next choose i side pair z history ψ
  have hPaths (a : Qubits i.val × SourceAxisRequest) :
      (T a).paths k Finset.univ history =
        ∑ r : SourceRecord S κ L first, ∑ b : Qubits 9,
          let p := nativeSourceOriginalPacket S κ L first (forcedSourceQuestion i a.2) r
          let φ := nativeSourcePhaseBranchKet S κ L first next anchor (forcedSourceAxes i a.2) decode pair z r ψ ∘
            retainedLayoutBasis (nativeSourceWidth n k)
          let χ := retainedRecordedKet b (runLayered (defectRecordedTail (nativeSourceWidth n k) axes i side a.1) φ) ∘
            retainedLayoutBasis (nativeSourceWidth n k)
          Finsupp.single (history++[(p.1,p.2,b)],χ) 1 := by
    unfold NativeSourceReservedBranches.paths
    rw [Fintype.sum_prod_type]
    rfl
  rw [Fintype.sum_prod_type,nativeSourceRetainedExtraWeight_forced]
  calc
    _ = w • ∑ a : Qubits i.val, v • ∑ W : SourceAxisRequest, (T (a,W)).paths k Finset.univ history := by
      simp only [hPaths]
      exact hPhase
    _ = _ := by simp only [Finset.smul_sum,← mul_smul,w,v]

/-- The actual forced-axis preparation and original reserved response
give the average of their independently chosen labelled densities. -/
theorem nativeSourceForcedPhase_labelPaths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (i : Fin 19) (side : Bool) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((some i,side),pair) z
    let T (a : Qubits i.val × SourceAxisRequest) :=
      nativeSourceReconstructedBranches S κ L first next anchor (forcedSourceAxes i a.2) (forcedSourceQuestion i a.2)
        decode pair z (defectRecordedTail (nativeSourceWidth n k) axes i side a.1) ψ
    let w := nativeSourceRetainedExtraWeight (.inr (((some i,side),pair),z))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a : Qubits i.val × SourceAxisRequest, w • (T a).density Finset.univ next anchor (nativeSourceLabels history) := by
  intro choose K T w
  have hFirst := nativeSourceForcedBranches_paths k S κ L first next anchor axes reference decode i side pair z history ψ
  exact (congrArg (fun x => nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor x)) hFirst).trans
    (cvqcPrivate11_nativeSourceReservedBranches_weighted k T Finset.univ next anchor history (fun _ => w))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLocalCosts


set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem cvqcPrivate12_nativeSourceLocalSize_append {n : ℕ} (C D : Layered n) :
    numInstr (C++D) = numInstr C+numInstr D := by simp [numInstr]

/-- The literal first and second responses each use their own original
prover gates, with one copy of each raw measured wire. -/
theorem nativeSourceFixedAttempt_size {S : QFHEScheme} {κ L bits tape : ℕ} (P : Prover) (k i : ℕ)
    (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (u : Fin (nativeOriginalSourceStep P k i false).outW.length ↪ Fin tape)
    (v : Fin (nativeOriginalSourceStep P k i true).outW.length ↪ Fin tape) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    numInstr (nativeSourceFixedAttempt P k i request coins u v) ≤
      2*nativeSourceWidth P.n k+numInstr first.circ+first.outW.length+numInstr next.circ+next.outW.length := by
  intro first next
  rw [nativeSourceFixedAttempt,cvqcPrivate12_nativeSourceLocalSize_append]
  change numInstr (nativeSourceFixedReply first (rspAttemptFirstPacket request coins) u)+
    numInstr (nativeSourceFixedReply next request.secondMessage v) ≤ _
  have hFirst := nativeSourceFixedReply_size first (rspAttemptFirstPacket request coins) u
  have hNext := nativeSourceFixedReply_size next request.secondMessage v
  omega

/-- A compiled first phase uses the original response followed by
one copy of the common phase circuit on its allocated chart. -/
theorem nativeSourceTapeFirstPhase_size {n tape : ℕ} (first : RoundStep n) (message : Str)
    (raw : Fin first.outW.length ↪ Fin tape) (phase : Layered (regularTagWidth n+tape+2)) :
    numInstr (nativeSourceTapeFirstPhase first message raw phase) ≤
      n+numInstr first.circ+first.outW.length+numInstr phase := by
  simp only [nativeSourceTapeFirstPhase,cvqcPrivate12_nativeSourceLocalSize_append,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_right (nativeSourceFixedReply_size first message raw) _

/-- The diagnosis phase pays for the bounded classical formatter and
the physical extraction, then one fixed table of phase operations. -/
theorem nativeSourceTapeDiagnosisCircuit_size {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (D : DefectRecordLayout n (regularTagWidth n+tape)) (next : RoundStep n) (anchor : Fin 9)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) :
    numInstr (nativeSourceTapeDiagnosisCircuit M L w D next anchor pair z tail) ≤
      4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t)+numInstr (nativeMarkedExtraction next anchor)+
        (5^9*2^9)*(75*(2*96066+2)+9+numInstr tail)*(2*(2+35*(126*38+92))+75) := by
  simp only [nativeSourceTapeDiagnosisCircuit,cvqcPrivate12_nativeSourceLocalSize_append,NativeRoutedLookup.embedCircuit_numInstr]
  have hProgram := programCircuit_numInstr_le M cap t L w
  have hPhase := D.extractPhaseCircuit_size next anchor pair z tail
  exact (Nat.add_le_add hProgram hPhase).trans_eq (Nat.add_assoc _ _ _).symm

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLowPristineOperators


set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 3600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The entire retained-window ideal call changes only its private
axes and fresh reported bits. Its preceding original response product,
ciphertext record, reserved reply, and extraction anchor are shared. -/
theorem nativeSourceLowWindowBranch_pristineLabels (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord)
    (raw : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window none)
    (label₁ label₂ : Qubits 9) (hRequest : ∀ j ∈ window, request₁ j = request₂ j) :
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) none right window history₁ (raw.1,.inl (label₁,raw.2.1,raw.2.2))
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) none right window history₂ (raw.1,.inl (label₂,raw.2.1,raw.2.2))
    changed.ideal = left.ideal.withLabels (fun j => (axes₂ k j,label₂ j)) := by
  intro left changed
  let q₁ := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request₁ j)) window history₁ raw.1
  let q₂ := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request₂ j)) window history₂ raw.1
  let c := nativeWindowChoice reference decode anchor (fun j _ => axes₁ j) k q₁.1
  have hBefore : q₁.2 = q₂.2 :=
    nativeSourceOriginalRawWindowPath_matrix_of_tagResampling P S κ L k decode request₁ request₂ window history₁ history₂ raw.1 hRequest
  change (nativeSourceLowKeptBranch S κ L first next {c with axes := axes₂ k} (anchor k) none right q₂.1 q₂.2
    (.inl (label₂,raw.2.1,raw.2.2))).ideal =
      (nativeSourceLowKeptBranch S κ L first next c (anchor k) none right q₁.1 q₁.2
        (.inl (label₁,raw.2.1,raw.2.2))).ideal.withLabels (fun j => (axes₂ k j,label₂ j))
  rw [← hBefore]
  exact nativeSourceLowKeptBranch_ideal_tagResampling S κ L first next c (anchor k) q₁.1 q₂.1 q₁.2 raw.2.1 raw.2.2
    (axes₂ k) label₁ label₂ right

/-- A retained marked branch has the same physical operator when its
own private axes and raw packet are fixed throughout the resampling. -/
theorem nativeSourceLowWindowBranch_markedOperators (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (family : SourceDefectFamily) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord)
    (raw : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window (some family))
    (hRequest : ∀ j ∈ window, request₁ j = request₂ j) (hAxes : axes₁ k = axes₂ k) :
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) (some family) right window history₁ (raw.1,.inr raw.2)
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) (some family) right window history₂ (raw.1,.inr raw.2)
    changed.marked = left.marked := by
  intro left changed
  let q₁ := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request₁ j)) window history₁ raw.1
  let q₂ := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request₂ j)) window history₂ raw.1
  let c (a : SourceAxisRequest) : NativeSourceChoice := ⟨false,anchor k,a,reference,decode⟩
  have hBefore : q₁.2 = q₂.2 :=
    nativeSourceOriginalRawWindowPath_matrix_of_tagResampling P S κ L k decode request₁ request₂ window history₁ history₂ raw.1 hRequest
  change (nativeSourceLowKeptBranch S κ L first next (c (axes₂ k)) (anchor k) (some family) right q₂.1 q₂.2 (.inr raw.2)).marked =
    (nativeSourceLowKeptBranch S κ L first next (c (axes₁ k)) (anchor k) (some family) right q₁.1 q₁.2 (.inr raw.2)).marked
  have hc := congrArg (fun a : SourceAxisRequest =>
    (nativeSourceLowKeptBranch S κ L first next (c a) (anchor k) (some family) right q₂.1 q₂.2 (.inr raw.2)).marked) hAxes.symm
  refine hc.trans ?_
  rw [← hBefore]
  exact nativeSourceLowKeptBranch_marked_sameOperators S κ L first next (c (axes₁ k)) (anchor k) q₁.1 q₂.1 q₁.2
    family raw.2.1 raw.2.2 right

theorem nativeSourceLowWindowBranch_fill_pristine (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord) (family : Option SourceDefectFamily)
    (fixed : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window family)
    (u v : NativeSourceLowFreshLabel family) (hRequest : ∀ j ∈ window, request₁ j = request₂ j) (hNone : family = none) :
    let e := nativeSourceLowActiveWindowRaw_labelSplit P S κ L k first next reference window family
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) family right window history₁ (nativeSourceLowActiveWindowRaw_toRaw (P := P) (e.symm (fixed,u)))
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) family right window history₂ (nativeSourceLowActiveWindowRaw_toRaw (P := P) (e.symm (fixed,v)))
    let fresh := cast (congrArg NativeSourceLowFreshLabel hNone) v
    changed.ideal = left.ideal.withLabels (fun j => (axes₂ k j,fresh j)) := by
  subst family
  exact nativeSourceLowWindowBranch_pristineLabels P S κ L k first next decode request₁ request₂ anchor reference axes₁ axes₂
    right window history₁ history₂ fixed u v hRequest

theorem nativeSourceLowWindowBranch_fill_marked (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord) (family : Option SourceDefectFamily)
    (fixed : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window family)
    (u v : NativeSourceLowFreshLabel family) (hRequest : ∀ j ∈ window, request₁ j = request₂ j)
    (hAxes : axes₁ k = axes₂ k) (hMark : family.isSome = true) :
    let e := nativeSourceLowActiveWindowRaw_labelSplit P S κ L k first next reference window family
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) family right window history₁ (nativeSourceLowActiveWindowRaw_toRaw (P := P) (e.symm (fixed,u)))
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) family right window history₂ (nativeSourceLowActiveWindowRaw_toRaw (P := P) (e.symm (fixed,v)))
    changed.marked = left.marked := by
  cases family with
  | none => contradiction
  | some f =>
    exact nativeSourceLowWindowBranch_markedOperators P S κ L k first next decode request₁ request₂ anchor reference axes₁ axes₂
      f right window history₁ history₂ fixed hRequest hAxes

theorem nativeSourceLowWindowBranch_sameActiveMarked (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord) (family : Option SourceDefectFamily)
    (raw₁ raw₂ : NativeSourceLowActiveWindowRaw P S κ L k first next reference window family)
    (hRequest : ∀ j ∈ window, request₁ j = request₂ j)
    (hAxes : axes₁ k = axes₂ k) (hMark : family.isSome = true) (hRaw : raw₂ = raw₁) :
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) family right window history₁ (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw₁)
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) family right window history₂ (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw₂)
    changed.marked = left.marked := by
  subst raw₂
  cases family with
  | none => contradiction
  | some f =>
    exact nativeSourceLowWindowBranch_markedOperators P S κ L k first next decode request₁ request₂ anchor reference axes₁ axes₂
      f right window history₁ history₂ raw₁ hRequest hAxes

theorem nativeSourceLowWindowBranch_sameActivePristine (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord) (family : Option SourceDefectFamily)
    (raw₁ raw₂ : NativeSourceLowActiveWindowRaw P S κ L k first next reference window family)
    (hRequest : ∀ j ∈ window, request₁ j = request₂ j) (hNone : family = none) :
    let e := nativeSourceLowActiveWindowRaw_labelSplit P S κ L k first next reference window family
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) family right window history₁ (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw₁)
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) family right window history₂ (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw₂)
    let fresh := cast (congrArg NativeSourceLowFreshLabel hNone) (e raw₂).2
    (e raw₁).1 = (e raw₂).1 → changed.ideal = left.ideal.withLabels (fun j => (axes₂ k j,fresh j)) := by
  subst family
  intro e left changed fresh hRaw
  obtain ⟨b₁,v₁,r₁,s₁⟩ := raw₁
  obtain ⟨b₂,v₂,r₂,s₂⟩ := raw₂
  change (b₁,(r₁,s₁)) = (b₂,(r₂,s₂)) at hRaw
  obtain ⟨hb,hPacket⟩ := Prod.mk.inj hRaw
  obtain ⟨hr,hs⟩ := Prod.mk.inj hPacket
  subst b₂
  subst r₂
  subst s₂
  exact nativeSourceLowWindowBranch_pristineLabels P S κ L k first next decode request₁ request₂ anchor reference axes₁ axes₂
    right window history₁ history₂ (b₁,r₁,s₁) v₁ v₂ hRequest

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceRealPhaseAverage


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- A real retained source stage is the exact mixture of its
canonical fixed-cipher calls, keeping the original true decoded
label after both original replies. -/
theorem nativeSourceRealRetained_average {n tape : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits (first k).outW.length × Qubits (next k).outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      preparationBits (oldSourceLabel S κ L (first k) (axes k) decode (a.1,a.2,u)))
    (hKet : ∀ a u raw, let msg := (nativeSourceOriginalPacket S κ L (first k) (preparationQuestion 9 (axes k)) (a.1,a.2,u)).1
      (T a).call.ket (e a (u,raw)) ψ = Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
        (nativeSourceFixedAttemptKet (first k) (next k) msg [] (u,raw) ψ)) :
    let choose := nativeWindowChoice reference decode anchor (fun i _ => axes i)
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let labels := nativeSourceLabels history
    let out := nativeRetainedSecondTransform k (next k) (anchor k)
      (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history ρ))
    nativeSourceLabelDensity n (k+1) out =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) (Finsupp.single labels ρ) := by
  intro choose ρ labels out
  let C := RSPAttemptCipherCoins S κ L
  let R := Qubits (first k).outW.length × Qubits (next k).outW.length
  let E : (C × Qubits (first k).outW.length) ≃ SourceRecord S κ L (first k) := Equiv.prodAssoc _ _ _
  let q := preparationQuestion 9 (axes k)
  let v (r : SourceRecord S κ L (first k)) := preparationBits (oldSourceLabel S κ L (first k) (axes k) decode r)
  let φ (r : SourceRecord S κ L (first k)) (raw : Qubits (next k).outW.length) :=
    Steane.onRegister (regularTagInputWire (nativeSourceWidth n k)) (response (some (next k)) []
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) (first k) (q.fixedCode (Question.frameWidth 9)) ψ r)
        (show Outcome (some (next k)) from raw))
  let dyad (r : SourceRecord S κ L (first k)) (raw : Qubits (next k).outW.length) :=
    Matrix.vecMulVec (φ r raw) (star (φ r raw))
  have hReal := nativeSourceRealWindow_step S κ L k first next anchor (fun i _ => axes i) reference decode history ψ
  change out = _ at hReal
  have hDensity := congrArg (nativeSourceLabelDensity n (k+1)) hReal
  simp only [map_sum] at hDensity
  have hRecorded : nativeSourceLabelDensity n (k+1) out = ∑ r, ∑ raw, Finsupp.single (labels ++ [v r]) (dyad r raw) := by
    refine hDensity.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun raw _ => ?_)
    let p := nativeSourceOriginalPacket S κ L (first k) q r
    change nativeSourceLabelDensity n (k+1) (Finsupp.single (history++[(p.1,tup [p.2,List.ofFn raw],v r)]) (dyad r raw)) = _
    rw [nativeSourceLabelDensity_single,nativeSourceLabels_append]
  rw [hRecorded,← E.sum_comp (fun r => ∑ raw, Finsupp.single (labels ++ [v r]) (dyad r raw)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.sum_prod_type (fun r : R => Finsupp.single (labels ++ [v (E (a,r.1))]) (dyad (E (a,r.1)) r.2))]
  refine (T a).call.publicDensityStep_weighted (e a) (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)])
    labels ψ (nativeSourceCipherWeight S κ L) (fun r => labels ++ [v (E (a,r.1))]) (fun r => φ (E (a,r.1)) r.2)
    (fun r => congrArg (fun u => labels ++ [u]) (hLabel a r.1 r.2).symm) ?_
  intro r
  have h := nativeSourceRealRetainedBranch_fixedCipher S κ L (first k) (next k) (axes k) (E (a,r.1)) r.2 ψ
  exact h.trans (congrArg (fun ξ => nativeSourceCipherWeight S κ L • Matrix.vecMulVec ξ (star ξ)) (hKet a r.1 r.2).symm)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSavedPhasePaths


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical
attribute [local irreducible] nativeSourcePhaseBranchKet nativeMarkedSecondLinear nativeSourcePhaseKetStep

/-- The first saved-phase operation writes the decoded label to the
original protected reply record. -/
theorem nativeSourceSavedPhase_first {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes)
    let record (r : SourceRecord S κ L first) : NativeSourcePublicRecord :=
      ((packet r).1,(packet r).2,preparationBits (oldSourceLabel S κ L first axes decode r))
    let ket (r : SourceRecord S κ L first) : QState (regularTagWidth (nativeSourceWidth n k)) := nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘
      retainedLayoutBasis (nativeSourceWidth n k)
    nativeSourcePhaseKetStep k S κ L first next choose ((none,false),pair) z (Finsupp.single (history,ψ) 1) =
      ∑ r, Finsupp.single (history++[record r],ket r) 1 :=
  nativeSourceSavedPhaseKet_single k S κ L first next (fun _ => ⟨false,anchor,axes,reference,decode⟩) pair z history ψ

/-- The first physical saved-phase reply exposes its private decoded
label together with the live ket used by the reserved response. -/
noncomputable def nativeSourceSavedPhaseBranches {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4) (ψ : QState m) :
    NativeSourceReservedBranches m (SourceRecord S κ L first) where
  record r :=
    let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) r
    (packet.1,packet.2,preparationBits (oldSourceLabel S κ L first axes decode r))
  state r := nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis m

/-- Resolve both original replies of the saved phase and keep the exact
density in the verifier's decoded label sectors. -/
theorem nativeSourceSavedPhase_paths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let T := nativeSourceSavedPhaseBranches S κ L first next anchor axes decode pair z ψ
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,false),pair) z
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      T.density Finset.univ next anchor (nativeSourceLabels history) := by
  intro T choose K
  have hFirst : K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history :=
    nativeSourceSavedPhase_first k S κ L first next anchor axes reference decode pair z history ψ
  exact (congrArg (fun x => nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor x)) hFirst).trans
    (T.read_paths k Finset.univ next anchor history)

/-- The saved original paths and the fixed-cipher comparison use the
same matrix in each protected verifier label sector. -/
theorem nativeSourceSavedPhaseBranches_density_eq {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k)) :
    let T := nativeSourceSavedPhaseBranches S κ L first next anchor axes decode pair z ψ
    T.density Finset.univ next anchor labels =
      nativeSourceSavedPhaseLabelDensity k S κ L first next anchor axes decode pair z labels ψ := by
  intro T
  ext label x y
  simp only [NativeSourceReservedBranches.density,nativeSourceSavedPhaseLabelDensity,Finsupp.finsetSum_apply,
    Matrix.sum_apply,nativeSourceLabelDyad]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [T,nativeSourceSavedPhaseBranches,nativeSourceSavedPhaseOutput]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceUnretainedPhaseAverage


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The original tests and surplus attempts expose their exact vote
and quantum reply density with every original ciphertext still sampled. -/
theorem nativeSourceUnretainedLogged_average {n bits tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : RSPAttemptRequest) (setup : RSPAttemptSetupCoins bits)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n k) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      (nativeUnretainedPublicRecord S κ L first next decode request ((a.1,a.2,u),raw)).2.2)
    (hKet : ∀ a u raw, (T a).call.ket (e a (u,raw)) ψ = nativeSourceFixedAttemptKet first next
      (rspAttemptFirstPacket request (rspAttemptCoinsFromSections setup a)) request.secondMessage (u,raw) ψ) :
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let out := nativeUnretainedPublicTransform k S κ L first next decode (fun _ => request) (Finsupp.single history ρ)
    nativeSourceLabelDensity n k out =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) (Finsupp.single (nativeSourceLabels history) ρ) := by
  intro ρ out
  have hAdvice := nativeSourceUnretained_density_fixedAdvice k S κ L first next decode (fun _ => request) history setup ψ
  change out = _ at hAdvice
  rw [hAdvice,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  apply congrArg (fun D => nativeSourceCipherWeight S κ L • D)
  rw [nativeSourceFixedUnretainedDensity_single,map_sum]
  let R := Qubits first.outW.length × Qubits next.outW.length
  let key (r : R) := nativeUnretainedPublicRecord S κ L first next decode request ((a.1,a.2,r.1),r.2)
  let ket (r : R) := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket request (rspAttemptCoinsFromSections setup a))
    request.secondMessage r ψ
  let write (prev : List (Qubits 9)) (raw : (T a).call.Report) := prev ++ [(T a).label ((T a).call.record raw)]
  rw [(T a).call.publicDensityStep_single (e a) write (nativeSourceLabels history) ψ]
  let projected (r : R) := nativeSourceLabelDensity n k
    (Finsupp.single (history ++ [key r]) (Matrix.vecMulVec (ket r) (star (ket r))))
  have hSum : (∑ u : Qubits first.outW.length, nativeSourceLabelDensity n k
      (∑ raw : Qubits next.outW.length, Finsupp.single (history++[key (u,raw)])
        (Matrix.vecMulVec (ket (u,raw)) (star (ket (u,raw)))))) = ∑ r : R, projected r := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => map_sum (nativeSourceLabelDensity n k) _ _
  change _ = _
  refine hSum.trans (Finset.sum_congr rfl fun r _ => ?_)
  change nativeSourceLabelDensity n k (Finsupp.single (history++[key r]) (Matrix.vecMulVec (ket r) (star (ket r)))) =
    Finsupp.single (write (nativeSourceLabels history) (e a r))
      (Matrix.vecMulVec ((T a).call.ket (e a r) ψ) (star ((T a).call.ket (e a r) ψ)))
  rw [nativeSourceLabelDensity_single]
  have hAppend : nativeSourceLabels (history++[key r]) = write (nativeSourceLabels history) (e a r) := by
    have h := nativeSourceLabels_append history (key r).1 (key r).2.1 (key r).2.2
    exact h.trans (congrArg (fun v => nativeSourceLabels history ++ [v]) (hLabel a r.1 r.2).symm)
  rw [hAppend,hKet a r.1 r.2]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceChallengeAdviceCall


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The original unchallenged calls consume precisely their own
private advice. At the selected slot the caller instead receives the
genuine cipher draw. -/
noncomputable def nativeSourceChallengeAdviceCall {N : ℕ} {A : Fin N → Type*}
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (chosen : RSPAttemptCipherCoins S κ L → A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (i : Fin N) (a : NativeSourceChallengeAdvice S κ L selected mode i) : A i :=
  if h : i = selected then h.symm ▸ chosen (cast (if_pos h) a)
    else other ⟨i,h⟩ (cast (if_neg h) a)

/-- At the selected position the average draws exactly one
ciphertext, with the chosen local continuation already fixed. -/
theorem nativeSourceChallengeAdviceCall_selected_average {N : ℕ} {A : Fin N → Type*}
    [∀ j, AddCommMonoid (A j)] [∀ j, SMul ℝ (A j)]
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (chosen : RSPAttemptCipherCoins S κ L → A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val) :
    (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode selected a •
      nativeSourceChallengeAdviceCall S κ L selected mode chosen other selected a) =
      ∑ cipher, nativeSourceCipherWeight S κ L • chosen cipher := by
  let e : NativeSourceChallengeAdvice S κ L selected mode selected ≃ RSPAttemptCipherCoins S κ L := Equiv.cast (if_pos rfl)
  let value := nativeSourceChallengeAdviceCall S κ L selected mode chosen other selected
  have hAverage : (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode selected a • value a) =
      ∑ cipher, nativeSourceCipherWeight S κ L • value (e.symm cipher) :=
    nativeSourceChallengeAdvice_selected_sum S κ L selected mode value
  refine hAverage.trans (Finset.sum_congr rfl fun cipher _ => congrArg (nativeSourceCipherWeight S κ L • ·) ?_)
  unfold value nativeSourceChallengeAdviceCall
  rw [dif_pos rfl]
  exact congrArg chosen (e.apply_symm_apply cipher)

/-- Every other physical stage integrates only its own original
private advice. -/
theorem nativeSourceChallengeAdviceCall_other_average {N : ℕ} {A : Fin N → Type*}
    [∀ j, AddCommMonoid (A j)] [∀ j, SMul ℝ (A j)]
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (chosen : RSPAttemptCipherCoins S κ L → A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (j : {j : Fin N // j ≠ selected}) :
    (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode j.val a •
      nativeSourceChallengeAdviceCall S κ L selected mode chosen other j.val a) =
      ∑ a, nativeSourceAttemptAdviceWeight S κ L (mode j.val) • other j a := by
  let e : NativeSourceChallengeAdvice S κ L selected mode j.val ≃ NativeSourceAttemptAdvice S κ L (mode j.val) :=
    Equiv.cast (if_neg j.property)
  let value := nativeSourceChallengeAdviceCall S κ L selected mode chosen other j.val
  have hAverage : (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode j.val a • value a) =
      ∑ a, nativeSourceAttemptAdviceWeight S κ L (mode j.val) • value (e.symm a) :=
    nativeSourceChallengeAdvice_other_sum S κ L selected mode j.val j.property value
  refine hAverage.trans (Finset.sum_congr rfl fun a _ => congrArg (nativeSourceAttemptAdviceWeight S κ L (mode j.val) • ·) ?_)
  unfold value nativeSourceChallengeAdviceCall
  rw [dif_neg j.property]
  exact congrArg (other j) (e.apply_symm_apply a)

/-- Assemble the same fixed physical clock at every ciphertext.
The selected location initially has its actual empty comparison
stage, and all other locations use their own fixed private advice. -/
noncomputable def nativeSourceChallengeAdviceBase {N : ℕ} {A : Fin N → Type*}
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (cut : A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (rest : NativeSourceUnchallengedAdvice S κ L selected mode) (i : Fin N) : A i :=
  if h : i = selected then h.symm ▸ cut else other ⟨i,h⟩ (rest ⟨i,h⟩)

theorem nativeSourceChallengeAdviceBase_spec {N : ℕ} {A : Fin N → Type*}
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (cut : A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (rest : NativeSourceUnchallengedAdvice S κ L selected mode) :
    let B := nativeSourceChallengeAdviceBase S κ L selected mode cut other rest
    B selected = cut ∧ ∀ j : {j : Fin N // j ≠ selected}, B j.val = other j (rest j) := by
  intro B
  refine ⟨?_,?_⟩
  · simp only [B,nativeSourceChallengeAdviceBase,dite_true]
  · intro j
    simp only [B,nativeSourceChallengeAdviceBase,dif_neg j.property]

/-- Joining the advice reproduces the same dependent original array
with its single updated challenge slot. -/
theorem nativeSourceChallengeAdviceCall_update {N : ℕ} {A : Fin N → Type*}
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (chosen : RSPAttemptCipherCoins S κ L → A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (rest : NativeSourceUnchallengedAdvice S κ L selected mode) (cipher : RSPAttemptCipherCoins S κ L)
    (base : ∀ i, A i) (hBase : ∀ j : {j : Fin N // j ≠ selected}, base j.val = other j (rest j)) :
    (fun i => nativeSourceChallengeAdviceCall S κ L selected mode chosen other i
      ((nativeSourceChallengeAdviceEquiv S κ L selected mode).symm (rest,cipher) i)) =
      Function.update base selected (chosen cipher) := by
  let e := nativeSourceChallengeAdviceEquiv S κ L selected mode
  let packed := e.symm (rest,cipher)
  have hPacked : e packed = (rest,cipher) := e.apply_symm_apply _
  funext i
  by_cases hi : i = selected
  · subst i
    have hCipher : cast (if_pos (show selected = selected from rfl)) (packed selected) = cipher :=
      congrArg Prod.snd hPacked
    rw [Function.update_self,nativeSourceChallengeAdviceCall,dif_pos rfl]
    exact congrArg chosen hCipher
  · let j : {j : Fin N // j ≠ selected} := ⟨i,hi⟩
    have hRest : cast (if_neg hi) (packed i) = rest j := congrArg (fun a => a.1 j) hPacked
    rw [Function.update_of_ne hi,hBase j,nativeSourceChallengeAdviceCall,dif_neg hi]
    exact congrArg (other j) hRest

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceClockChallengeExperiment


set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- A common polynomial for the real clock, gated terminal, and the
native IND-CPA challenge compiler. -/
noncomputable def nativeSourceClockChallengeBudget : Polynomial ℕ :=
  Classical.choose nativeSourceRetainedCut_budget_polynomial

/-- Install one selected ciphertext in the original growing schedule.
All signed words share the exact prefix, later attempts and genuinely
guarded terminal. The native test and the normalized fixed-cipher
chronology then give the same weighted output. -/
theorem nativeSourceClockChallengeExperiment_exact {n coreWidth endWidth : ℕ}
    (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows)
    (width : Fin windows.tagged.length → ℕ)
    (T : ∀ j : Fin windows.tagged.length,
      NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank windows j.val))
        (nativeSourceWidth n (nativeSourceAttemptRank windows (j.val+1))) (width j))
    (cut : Fin windows.tagged.length) (hTag : (windows.tagged.get cut).2 = true)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank windows cut.val)))
    (anchor : Fin 9) (axes : SourceAxisRequest) (work : ℕ)
    (core : Fin coreWidth ↪ Fin (nativeSourceWidth n (nativeSourceAttemptRank windows windows.tagged.length))) :
    let N := windows.tagged.length
    let m := nativeSourceWidth n windows.before.length
    let rank := nativeSourceAttemptRank windows
    let live (j : ℕ) := nativeSourceWidth n (rank j)
    let grown := live cut.val
    let charts := nativeSourceAttemptChart n windows
    let e : regularTagWidth grown = live (cut.val+1) := by
      have hRank : nativeSourceAttemptRank windows cut.val+1 = nativeSourceAttemptRank windows (cut.val+1) := by
        rw [nativeSourceAttemptRank_succ,hTag]
        rfl
      exact congrArg (nativeSourceWidth n) hRank
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    ∀ (hWidth : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = width cut)
      (place : Fin (coreWidth+tape) ↪ Fin endWidth) (W : Layered endWidth) (passed : List (Fin endWidth × Bool))
      (E : List (Qubits 9) → Matrix (Qubits coreWidth) (Qubits coreWidth) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      let U (word : PublicSourceResidualWord) (msg : Str) :=
        nativeSourceSelectedClockCall first next msg anchor (word.circuit grown axes) work e hWidth
      let calls (word : PublicSourceResidualWord) (msg : Str) := Function.update T cut (U word msg)
      (∀ j, (T j).call.input.trans (charts (j.val+1)) = charts j.val) →
      T cut = nativeSourceSelectedClockCall first next [] anchor [] work e hWidth →
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (word : PublicSourceResidualWord) (msg : Str) (record : Qubits tape),
        (∀ i, ∃ raw : (calls word msg i).call.Report, record ∘ slot i = (calls word msg i).call.record raw) →
        ∀ φ : QState coreWidth, (∑ y : Qubits endWidth, if passed.all (fun t => y t.1 == t.2) then
          ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) = (quad (E (read N record)) φ).re) →
      ∃ experiment : NativeSourceGuardedExperiment,
        (∀ K C budget : ℕ,
          (∀ j, numInstr (T j).call.circuit ≤ budget) → N ≤ budget → m+endWidth+tape ≤ budget →
          (∑ i, (T i).tests.length)+passed.length ≤ budget →
          first.inW.length+numInstr first.circ+first.outW.length ≤ budget →
          numInstr (nativeMarkedExtraction next anchor)+regularTagWidth grown+
            numInstr (reentryResponseStep next anchor []).circ+(reentryResponseStep next anchor []).outW.length ≤ budget →
          tape+numInstr W ≤ budget → K ≤ budget → C ≤ budget →
          ∀ word, experiment.cost K C word ≤ nativeSourceClockChallengeBudget.eval budget) ∧
        ∀ (word : PublicSourceResidualWord) (q : Question 9),
          experiment.value S κ L word q =
            ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L * finish (
              dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
                (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
                (fun i => (calls word (nativeSourceSelectedMessage S κ L q cipher) i).labelStep)) := by
  intro N m rank live grown charts e tape slot read hWidth place W passed E finish U calls hCharts hBase hFinish hEffect
  let early (j : Fin cut.val) := nativeSourceAttemptChartTo n windows (j.val+1) cut.val j.isLt
  let chart := (finCongr e).toEmbedding.trans (charts (cut.val+1))
  let main := chart.trans (coreWire m endWidth)
  let put := ((finCongr hWidth).toEmbedding.trans (slot cut))
  let raw := (nativeSourceAttemptFirstRaw first.outW.length (reentryResponseStep next anchor []).outW.length work).trans put
  let answer := (nativeSourceAttemptAnswer first.outW.length (reentryResponseStep next anchor []).outW.length work).trans put
  let second := (nativeSourceAttemptSecondRaw first.outW.length (reentryResponseStep next anchor []).outW.length work).trans put
  let source := core.trans (charts N)
  let endCircuit := nativeSourceOrderedCopiedTerminal source place W
  let marked := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire coreWidth tape).trans place)).trans
    (nativeSourceTerminalOrder m tape endWidth).toEmbedding
  let tests := (List.ofFn fun j => (T j).placedTests (m+endWidth) (slot j)).flatten ++ passed.map (fun t => (marked t.1,t.2))
  let stages := List.ofFn fun j => (T j).call.placed ((charts (j.val+1)).trans (coreWire m endWidth)) (slot j)
  let a := nativeSourceTapeSeed width (fun j => (T j).call.seed)
  let prep := nativeSourceTapeOrderedPrefix (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) slot cut early a
  let tail := (stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ endCircuit
  refine ⟨nativeSourceRetainedCutExperiment main first next prep anchor axes raw answer second tail tests,?_,?_⟩
  · intro K C budget hLocal hCount hArena hChecks hFirst hNext hEnd hK hC word
    have hCheckCount : tests.length ≤ budget := by
      simpa only [tests,List.length_append,List.length_map,List.length_flatten,List.map_ofFn,List.sum_ofFn,
        NativeSourceLoggedCall.placedTests,Function.comp_def] using hChecks
    have hEndCount : numInstr endCircuit ≤ budget :=
      (nativeSourceOrderedCopiedTerminal_size source place W).trans hEnd
    exact Classical.choose_spec nativeSourceRetainedCut_budget_polynomial
      (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) slot cut early
      (fun j => (charts j.val).trans (coreWire m endWidth)) main a first next anchor axes raw answer second
      endCircuit tests K C budget word hLocal hCount hArena hCheckCount hFirst hNext hEndCount hK hC
  · intro word q
    have hEarly (j : Fin cut.val) :
        (early j).trans ((regularTagInputWire grown).trans chart) = charts (j.val+1) :=
      nativeSourceAttemptCut_prefix_chart n windows cut hTag (j.val+1) j.isLt
    have hStatic (msg : Str) : (U word msg).call.seed = (T cut).call.seed ∧ (U word msg).call.input = (T cut).call.input ∧
        (U word msg).ports = (T cut).ports ∧ (U word msg).tests = (T cut).tests := by
      rw [hBase]
      exact nativeSourceSelectedClockCall_static first next msg [] anchor (word.circuit grown axes) [] work e hWidth
    have hSeed : (T cut).call.seed ∘ (finCongr hWidth).toEmbedding =
        nativeSourceAttemptSeed first.outW.length (reentryResponseStep next anchor []).outW.length work := by
      rw [hBase]
      exact nativeSourceSelectedClockCall_seed first next [] anchor [] work e hWidth
    obtain ⟨hRaw,hBlank,hAnswer,hSecond⟩ :=
      nativeSourceChallengeSlot_ready width cut first next anchor work (fun j => (T j).call.seed) hWidth hSeed
    have hPlaced (msg : Str) :
        ((U word msg).call.placed ((charts (cut.val+1)).trans (coreWire m endWidth)) (slot cut)).circuit =
          Steane.embedCircuit (sourceTapeChartPlacement main tape)
            (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit grown axes) raw answer second) :=
      nativeSourceSelectedClockCall_placed first next msg anchor (word.circuit grown axes) work e hWidth
        ((charts (cut.val+1)).trans (coreWire m endWidth)) (slot cut)
    exact nativeSourceRetainedGroupedCut_labels_onRecords S κ L q live width T cut (U word) charts hCharts
      early chart hEarly (fun msg => (hStatic msg).1) (fun msg => (hStatic msg).2.1)
      (fun msg => (hStatic msg).2.2.1) (fun msg => (hStatic msg).2.2.2) first next anchor axes word core
      raw answer second place W passed E finish hFinish (hEffect word) hRaw hBlank hAnswer hSecond hPlaced

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceIdealRetainedAverage


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeCompleteSourceCall nativeMarkedSecondLinear nativeSourceSelectedFirstKet nativeIdealTwirlWord

private theorem cvqcPrivate19_nativeSourceIdealDyads_sum {A : Type*} [Fintype A] {m : ℕ}
    (T : NativeSourceReservedBranches m (Qubits 9 × (A ⊕ IdealTwirlCoins × A)))
    (next : RoundStep m) (anchor : Fin 9) (labels : List (Qubits 9)) (w : ℝ) (hW : 0 ≤ w)
    (before : IdealTwirlCoins → A → Qubits 9 → QState (regularTagWidth m))
    (hLabel : ∀ v r, (T.record (v,r)).2.2 = v)
    (hZero : ∀ v r, T.state (v,.inl r) = 0)
    (hScale : ∀ i r v, T.state (v,.inr (i,r)) = (Real.sqrt w : ℂ) • before i r v) :
    let output (i : IdealTwirlCoins) (r : A) (v : Qubits 9) (b : Qubits next.outW.length) :=
      nativeMarkedSecondLinear next anchor [] b (before i r v)
    T.density Finset.univ next anchor labels =
      ∑ i : IdealTwirlCoins, w • ∑ r : A, ∑ v : Qubits 9, ∑ b : Qubits next.outW.length,
        Finsupp.single (labels++[v]) (Matrix.vecMulVec (output i r v b) (star (output i r v b))) := by
  intro output
  have hDyad (i : IdealTwirlCoins) (r : A) (v : Qubits 9) (b : Qubits next.outW.length) :
      let φ := nativeMarkedSecondLinear next anchor [] b (T.state (v,.inr (i,r)))
      Matrix.vecMulVec φ (star φ) = w • Matrix.vecMulVec (output i r v b) (star (output i r v b)) := by
    intro φ
    let B := nativeMarkedSecondLinear next anchor [] b
    have hBefore : T.state (v,.inr (i,r)) = (Real.sqrt w : ℂ) • (Real.sqrt 1 : ℂ) • before i r v := by
      simpa only [Real.sqrt_one,Complex.ofReal_one,one_smul] using hScale i r v
    simpa only [mul_one] using
      nativeSourceWeightedDyad_afterLinear w 1 hW zero_le_one B (T.state (v,.inr (i,r))) (before i r v) hBefore
  let row (v : Qubits 9) (r : A ⊕ IdealTwirlCoins × A) :=
    ∑ b : Qubits next.outW.length,
      let φ := nativeMarkedSecondLinear next anchor [] b (T.state (v,r))
      Finsupp.single (labels++[(T.record (v,r)).2.2]) (Matrix.vecMulVec φ (star φ))
  let term (v : Qubits 9) (i : IdealTwirlCoins) (r : A) (b : Qubits next.outW.length) :=
    Finsupp.single (labels++[v]) (w • Matrix.vecMulVec (output i r v b) (star (output i r v b)))
  have hRow (v : Qubits 9) :
      (∑ r, row v r) = ∑ i : IdealTwirlCoins, ∑ r : A, ∑ b : Qubits next.outW.length, term v i r b := by
    rw [Fintype.sum_sum_type]
    have hNone (r : A) : row v (.inl r) = 0 := by
      simp only [row,hZero,map_zero,star_zero,Matrix.vecMulVec_zero,Finsupp.single_zero,Finset.sum_const_zero]
    simp only [hNone,Finset.sum_const_zero,zero_add]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hLabel]
    exact congrArg (Finsupp.single (labels++[v])) (hDyad i r v b)
  calc
    _ = ∑ v : Qubits 9, ∑ r, row v r := Fintype.sum_prod_type _
    _ = ∑ v : Qubits 9, ∑ i : IdealTwirlCoins, ∑ r : A, ∑ b : Qubits next.outW.length, term v i r b :=
      Finset.sum_congr rfl fun v _ => hRow v
    _ = ∑ i : IdealTwirlCoins, ∑ v : Qubits 9, ∑ r : A, ∑ b : Qubits next.outW.length, term v i r b := Finset.sum_comm
    _ = ∑ i : IdealTwirlCoins, ∑ r : A, ∑ v : Qubits 9, ∑ b : Qubits next.outW.length, term v i r b :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [term,Finset.smul_sum,Finsupp.smul_single]

private theorem cvqcPrivate19_nativeSourceIdealPreparation_zero {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (c : NativeSourceChoice) (hIdeal : c.ideal = true)
    (ψ : QState m) (v : Qubits 9) (r : SourceRecord S κ L first) :
    (nativeSourcePreparationBranches S κ L first next c ψ).state (v,.inl r) = 0 := by
  change (nativeCompleteSourceCall S κ L first next c).op (v,.inl r) *ᵥ ψ = 0
  rw [nativeSourceIdealOp_real_zero S κ L first next c hIdeal v r,Matrix.zero_mulVec]

/-- The original ideal retained density, including both literal replies,
is exactly the weighted sum of selected reference-question word dyads. -/
theorem nativeSourceIdealPreparation_readRaw {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (labels : List (Qubits 9)) (ψ : QState m) :
    let c : NativeSourceChoice := ⟨true,anchor,axes,reference,decode⟩
    let T := nativeSourcePreparationBranches S κ L first next c ψ
    let word (i : IdealTwirlCoins) := nativeIdealTwirlWord m i ++ reconstructionCircuit (retainedLabelLayout m) axes
    let before (i : IdealTwirlCoins) (r : SourceRecord S κ L first) (v : Qubits 9) :=
      nativeSourceSelectedFirstKet S κ L first next anchor reference (word i) r v ψ
    T.density Finset.univ next anchor labels = ∑ i : IdealTwirlCoins, (1/2 : ℝ)^19 •
      ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9, ∑ b : Qubits next.outW.length,
        let φ := nativeMarkedSecondLinear next anchor [] b (before i r v)
        Finsupp.single (labels++[v]) (Matrix.vecMulVec φ (star φ)) := by
  intro c T word before
  have hLabel (v : Qubits 9) (r : NativePreparationRecord S κ L first) : (T.record (v,r)).2.2 = v := by
    cases r <;> rfl
  have hScale (i : IdealTwirlCoins) (r : SourceRecord S κ L first) (v : Qubits 9) :
      T.state (v,.inr (i,r)) = (Real.sqrt ((1/2 : ℝ)^19) : ℂ) • before i r v :=
    nativeSourceIdealFirstBranch_scaled S κ L first next anchor axes reference decode r i v ψ
  exact @cvqcPrivate19_nativeSourceIdealDyads_sum (SourceRecord S κ L first) inferInstance m T next anchor labels
    ((1/2 : ℝ)^19) (by positivity) before hLabel
    (cvqcPrivate19_nativeSourceIdealPreparation_zero S κ L first next c rfl ψ) hScale

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLiteralChallenge


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Applying the final grouped source effect to the original
chronology separates the selected ciphertext from all other advice. -/
theorem nativeSourceLiteralChallenge_terminal {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows) (init : V 0)
    (unretained : ∀ k, ℕ → V k →ₗ[ℝ] V k) (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1))
    (selected : Fin windows.tagged.length) (mode : Fin windows.tagged.length → Option SourcePhysicalPhaseMode)
    (call : ∀ i, NativeSourceChallengeAdvice S κ L selected mode i →
      V (nativeSourceAttemptRank windows i.val) →ₗ[ℝ] V (nativeSourceAttemptRank windows (i.val+1)))
    (observe : V windows.before.length →ₗ[ℝ] ℝ) :
    let N := windows.tagged.length
    let K := windows.before.length
    let rank := nativeSourceAttemptRank windows
    let weight := nativeSourceChallengeAdviceWeight S κ L selected mode
    let result := nativeAttemptWindow (unretained K) windows.after
      (dependentChronologicalApply V init K (fun i => (retained i.val (windows.before.get i).2).comp
        (nativeAttemptWindow (unretained i.val) (windows.before.get i).1)))
    let emit (s : Sigma V) (tag : ℕ × Bool) : Sigma V :=
      if tag.2 then ⟨s.1+1,retained s.1 tag.1 s.2⟩ else ⟨s.1,unretained s.1 tag.1 s.2⟩
    let read (x : V (rank N)) := observe (cast (congrArg V (nativeSourceAttemptRank_final windows)) x)
    let e := nativeSourceChallengeAdviceEquiv S κ L selected mode
    (∀ (i : Fin N) (u : V (rank i.val)), emit ⟨rank i.val,u⟩ (windows.tagged.get i) =
      ⟨rank (i.val+1),(∑ a, weight i a • call i a) u⟩) →
    observe result = ∑ rest : NativeSourceUnchallengedAdvice S κ L selected mode,
      nativeSourceUnchallengedAdviceWeight S κ L selected mode *
        ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L *
          read (dependentChronologicalApply (fun k => V (rank k)) init N (fun i => call i (e.symm (rest,cipher) i))) := by
  intro N K rank weight result emit read e hCall
  let Advice := NativeSourceChallengeAdvice S κ L selected mode
  let final (a : ∀ i, Advice i) := read (dependentChronologicalApply (fun k => V (rank k)) init N (fun i => call i (a i)))
  have h := nativeSourceLiteralWindow_independentAdvice windows init unretained retained Advice weight call hCall
  calc
    _ = ∑ a : ∀ i, Advice i, (∏ i, weight i (a i)) * final a := by
      have hObs := congrArg observe h
      simpa only [map_sum,map_smul,smul_eq_mul,final,read] using hObs
    _ = _ := nativeSourceChallengeAdvice_split S κ L selected mode final

/-- The actual terminal reads the same original core after identifying
the equal final live ranks of the clock and retained windows. -/
theorem nativeSourceLabelObservable_cast {n k j : ℕ} (h : k = j)
    (effect : List (Qubits 9) → Matrix (Qubits n) (Qubits n) ℂ)
    (ρ : List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLabelObservable n j effect
      (cast (congrArg (fun u => List (Qubits 9) →₀
        Matrix (Qubits (nativeSourceWidth n u)) (Qubits (nativeSourceWidth n u)) ℂ) h) ρ) =
      nativeSourceLabelObservable n k effect ρ := by
  subst j
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLoggedPhaseBudget


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem cvqcPrivate21_localNumInstr_append {n : ℕ} (a b : Layered n) : numInstr (a++b) = numInstr a+numInstr b := by
  simp [numInstr]

/-- Moving the existing reconstructed label to its protected row
uses at most one copy and one clearing CNOT for each of its nine bits. -/
theorem nativeSourceTapeReentry_move_size {n tape : ℕ} (answer : Fin 9 ↪ Fin tape) :
    numInstr (nativeSourceTapeReentryLayout n tape answer).moveLabel ≤ 18 := by
  unfold MarkedReentryLayout.moveLabel
  rw [cvqcPrivate21_localNumInstr_append,show (18 : ℕ) = 9 + 9 by decide]
  exact Nat.add_le_add (NativeWireGather.circuit_numInstr_le _) (NativeWireGather.circuit_numInstr_le _)

/-- Count the original reply gates, bounded diagnosis formatter,
retained transformation, and original reserved response. -/
noncomputable def nativeSourceLoggedPhaseCostForGates {n : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap time : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (tailGates : ℕ) : ℕ :=
  let second := reentryResponseStep next anchor []
  n + numInstr first.circ + first.outW.length +
    (4*cap + numInstr (Padded.circuit M.toTM2ComputableAux cap time) + numInstr (nativeMarkedExtraction next anchor) +
      (5^9*2^9)*(75*(2*96066+2)+9+tailGates)*(2*(2+35*(126*38+92))+75)) +
    (18 + regularTagWidth n + numInstr second.circ + second.outW.length)

noncomputable def nativeSourceLoggedPhaseCost {n : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap time : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (tail : Layered (regularTagWidth n)) : ℕ :=
  nativeSourceLoggedPhaseCostForGates M cap time first next anchor (numInstr tail)

theorem nativeSourceLoggedPhaseCost_le {n : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap time : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (tail : Layered (regularTagWidth n)) (B : ℕ)
    (hTail : numInstr tail ≤ B) :
    nativeSourceLoggedPhaseCost M cap time first next anchor tail ≤
      nativeSourceLoggedPhaseCostForGates M cap time first next anchor B := by
  dsimp only [nativeSourceLoggedPhaseCost,nativeSourceLoggedPhaseCostForGates]
  gcongr

theorem nativeSourceLoggedPhase_size {n tape width cap time : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (layout : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap time))
    (w : Template width) (D : DefectRecordLayout n (regularTagWidth n+tape))
    (first next : RoundStep n) (anchor : Fin 9) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (msg : Str) (raw : Fin first.outW.length ↪ Fin tape)
    (reply : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (move : Layered (regularTagWidth n+tape)) (hMove : numInstr move ≤ 18) :
    let layer := nativeSourceTapeDiagnosisCircuit M layout w D next anchor pair z tail
    let second := move ++ nativeSourceFixedReply (reentryResponseStep next anchor []) [] reply
    numInstr (nativeSourceTapeFirstPhase first msg raw layer ++
      Steane.embedCircuit (coreWire (regularTagWidth n+tape) 2) second) ≤
      nativeSourceLoggedPhaseCost M cap time first next anchor tail := by
  intro layer second
  have hFirst := nativeSourceTapeFirstPhase_size first msg raw layer
  have hLayer := nativeSourceTapeDiagnosisCircuit_size M layout w D next anchor pair z tail
  have hReply := nativeSourceFixedReply_size (reentryResponseStep next anchor []) [] reply
  change numInstr layer ≤ _ at hLayer
  simp only [cvqcPrivate21_localNumInstr_append,NativeRoutedLookup.embedCircuit_numInstr,second,nativeSourceLoggedPhaseCost,
    nativeSourceLoggedPhaseCostForGates]
  omega

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLowSignedHistory


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Matrix Kronecker Classical

private theorem cvqcPrivate22_sourceSignedIdealLabel_eq {S : QFHEScheme} {κ L n : ℕ}
    (J : NativeSourceFixedIdealCall S κ L n) (label : Fin 9 → Axis × Bool)
    (h : ∀ j, label j = (J.choice.axes j,J.label j)) : J.withLabels label = J := by
  rw [show label = (fun j => (J.choice.axes j,J.label j)) from funext h]
  cases J
  rfl

/-- A retained raw window has its original signed map when the
pristine input reads the same private label and the marked sides use
the original paired Kraus refinements. -/
theorem nativeSourceLowSignedBranch_matches {S : QFHEScheme} {κ L n N : ℕ}
    (first : ∀ i : Fin N, RoundStep (nativeSourceWidth n i.val))
    (left right : ∀ i : Fin N, NativeSourceLowKeptBranch S κ L (first i))
    (family : Fin N → Option SourceDefectFamily) (D : Finset (Fin N))
    (label : Fin N → Fin 9 → Axis × Bool)
    (hD : ∀ i, i ∈ D ↔ (family i).isSome = true)
    (hLabel : ∀ i, i ∉ D → ∀ j, label i j = ((left i).ideal.choice.axes j,(left i).ideal.label j)) (i : Fin N) :
    nativeSourceLowSignedBranchLinear (left i) (right i) (family i) =
      nativeSourceSignedOrientationStep (fun k => (left k).ideal.withLabels (label k)) D
        (fun k => NativeSourceMarkedSideKrausIndex S κ L (first k))
        (fun k => (left k).marked) (fun k => (right k).marked) none i := by
  cases h : family i with
  | none =>
    have hi : i ∉ D := fun hi => by simpa only [h,Option.isSome_none,Bool.false_eq_true] using (hD i).mp hi
    have hJ := cvqcPrivate22_sourceSignedIdealLabel_eq (left i).ideal (label i) (hLabel i hi)
    simp only [nativeSourceLowSignedBranchLinear,nativeSourceSignedOrientationStep,if_neg hi,hJ]
  | some f =>
    have hi : i ∈ D := (hD i).mpr (by rw [h]; rfl)
    simp only [nativeSourceLowSignedBranchLinear,nativeSourceSignedOrientationStep,if_pos hi]

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

/-- An original signed source branch can expose its shared orientation
tape at the exact final physical observation. The supplied chronology
is related to the actual operator one retained window at a time. -/
theorem NativeSourceOrientationHistory.signedOriginalMass_read {V : ℕ → Type}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (read : V (r*r) → ℝ) (input : V 0) (steps : ∀ i : Fin (r*r), V i.val →ₗ[ℝ] V (i.val+1))
    (hRead : read (dependentChronologicalApply V input (r*r) steps) = x.signedOriginalMass marks a right) :
    read (dependentChronologicalApply V input (r*r) steps) =
      ∑ s : Fin (r*r) → Bool, nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding) *
        ({x with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedPhysicalMass marks a right :=
  hRead.trans (x.signedOriginalMass_copied marks a right)

/-- The observation of the original raw signed history includes the
same trailing response and given physical effect as the orientation
history. The marked and pristine maps are matched locally. -/
theorem NativeSourceOrientationHistory.signedOriginalMass_native
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (steps : ∀ i : Fin (r*r), Matrix (Qubits (nativeSourceWidth n i.val)) (Qubits (nativeSourceWidth n i.val)) ℂ
      →ₗ[ℝ] Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n (i.val+1))) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (history : List NativeSourcePublicRecord) (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hFinish : ∀ Y, x.finish (Y ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r)) =
        nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * Y * trailingᴴ)))
    (hStep : ∀ i, steps i =
      nativeSourceSignedOrientationStep (fun j => (x.calls j).withLabels (x.labels marks a ((rspTagVertexOrder r).symm j)))
        (marks.map (rspTagVertexOrder r).toEmbedding) I x.defect right none i) :
    let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
    let Y := dependentChronologicalApply V x.input (r*r) steps
    nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * Y * trailingᴴ)) =
      x.signedOriginalMass marks a right := by
  intro V Y
  refine (hFinish Y).symm.trans ?_
  have hY := congrArg (dependentChronologicalApply V x.input (r*r)) (funext hStep)
  let read (Y : V (r*r)) := x.finish (Y ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r))
  exact congrArg read hY

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMinorityCountBound


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1650000

namespace QSampVerif.HNTest.NativeLabel

open scoped BigOperators

/-- The relative Bell penalty and the marked moment scale cancel the
coefficient at every smaller mark count. Summing the disjoint count
events adds no count-dependent loss. -/
theorem nativeSourceMinority_countSum_le (K d : ℕ) (hd : 0 < d) (hdK : d ≤ K) (error : ℝ) (hError : 0 ≤ error)
    (M : Bool → ℕ → ℝ) (hM : ∀ b j, 0 ≤ M b j)
    (hTotal : ∀ b, (∑ j ∈ Finset.range d, M b j) ≤ Real.exp ((101/100 : ℝ)*d)+error)
    (value : ℕ → ℝ) :
    let r := (d : ℝ)/(2*K)
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let α := (8-5*Real.sqrt 2)/2
    (∀ j < d, |value j| ≤ (24/25 : ℝ)^(α*(256*(d : ℝ))-8*j) *
      (Real.exp (-s*j/2)/(r^j*(1-r)^(K-j)/(63 : ℝ)^j)) * Real.sqrt (M false j) * Real.sqrt (M true j)) →
    |∑ j ∈ Finset.range d, value j| ≤ Real.exp (-(315/100 : ℝ)*d)+error := by
  intro r s α hCount
  let q : ℝ := 24/25
  let t := α*(256*(d : ℝ))
  let factor := q^t*((1-r)^K)⁻¹
  let ratio := ((1-r)*(25/24 : ℝ)^8)/64
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hDK : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hr : 0 < r := div_pos hD (by positivity)
  have hrOne : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hComplement : 0 < 1-r := sub_pos.mpr hrOne
  have hBase : 0 < q := by unfold q; norm_num
  have hFactor : 0 ≤ factor := by unfold factor; positivity
  have hRatio : 0 ≤ ratio := by unfold ratio; positivity
  have hRatioOne : ratio ≤ 1 := sourceMinority_mark_ratio_le r hr.le
  have hRate : Real.exp (-s/2) = r/(64*63) := by
    have hb : 0 < (d : ℝ)/K := div_pos hD hK
    unfold s
    rw [show -(2*Real.log (128*63/((d : ℝ)/K)))/2 = -Real.log (128*63/((d : ℝ)/K)) by ring,
      Real.exp_neg,Real.exp_log (by positivity)]
    unfold r
    field_simp
    ring
  have hWeight (j : ℕ) (hj : j ≤ K) : q^(t-8*j) *
      (Real.exp (-s*j/2)/(r^j*(1-r)^(K-j)/(63 : ℝ)^j)) = factor*ratio^j := by
    have hExp : Real.exp (-s*j/2) = (r/(64*63))^j := by
      rw [show -s*(j : ℝ)/2 = j*(-s/2) by ring,Real.exp_nat_mul,hRate]
    have hLoss : q^(t-8*j) = q^t*((25/24 : ℝ)^8)^j := by
      rw [Real.rpow_sub hBase,show (8 : ℝ)*(j : ℝ) = ((8*j : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast,pow_mul,div_eq_mul_inv,← inv_pow,← inv_pow]
      rw [show q⁻¹ = (25/24 : ℝ) by unfold q; norm_num]
    have hKpow : (1-r)^(K-j)*(1-r)^j = (1-r)^K := by rw [← pow_add,Nat.sub_add_cancel hj]
    rw [hLoss,hExp]
    unfold factor ratio
    rw [← hKpow]
    simp only [div_pow,mul_pow]
    field_simp [hr.ne',hComplement.ne']
  have hTerm (j : ℕ) (hj : j ∈ Finset.range d) : |value j| ≤ factor * (Real.sqrt (M false j) * Real.sqrt (M true j)) := by
    have h := hCount j (Finset.mem_range.mp hj)
    change |value j| ≤ q^(t-8*j) * (Real.exp (-s*j/2)/(r^j*(1-r)^(K-j)/(63 : ℝ)^j)) * _ * _ at h
    rw [hWeight j ((Finset.mem_range.mp hj).le.trans hdK),mul_assoc,mul_assoc] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hFactor)
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hRatio hRatioOne)
  let B := Real.exp ((101/100 : ℝ)*d)+error
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ j ∈ Finset.range d, |value j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ factor * ∑ j ∈ Finset.range d, Real.sqrt (M false j) * Real.sqrt (M true j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hTerm
    _ ≤ factor * (Real.sqrt (∑ j ∈ Finset.range d, M false j) * Real.sqrt (∑ j ∈ Finset.range d, M true j)) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ (hM false) (hM true)) hFactor
    _ ≤ factor*B := by
      apply mul_le_mul_of_nonneg_left _ hFactor
      rw [← Real.mul_self_sqrt hB]
      exact mul_le_mul (Real.sqrt_le_sqrt (hTotal false)) (Real.sqrt_le_sqrt (hTotal true)) (by positivity) (by positivity)
    _ ≤ _ := nativeSourceMinority_moment_le K d hd hdK error hError

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOrdinaryLoggedPaths


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private theorem cvqcPrivate24_nativeSourceKetDensity_one {n : ℕ} (k : ℕ)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    nativeSourceKetDensity n k (Finsupp.single (history,ψ) 1) =
      Finsupp.single history (Matrix.vecMulVec ψ (star ψ)) := by
  simp only [nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul]

/-- Every original test or surplus preparation is the average of its
physical two-reply circuit with fixed independently sampled coins. -/
theorem nativeSourceUnretainedLogged_labelPaths {n bits tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : RSPAttemptRequest) (setup : RSPAttemptSetupCoins bits)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n k) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      (nativeUnretainedPublicRecord S κ L first next decode request ((a.1,a.2,u),raw)).2.2)
    (hKet : ∀ a u raw, (T a).call.ket (e a (u,raw)) ψ = nativeSourceFixedAttemptKet first next
      (rspAttemptFirstPacket request (rspAttemptCoinsFromSections setup a)) request.secondMessage (u,raw) ψ) :
    let K := nativeUnretainedKetStep k S κ L first next decode (fun _ => request)
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n k (K (Finsupp.single (history,ψ) 1)) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun labels raw => labels++[(T a).label ((T a).call.record raw)]) x := by
  intro K x
  let D := nativeSourceLabelDensity n k
  let U := nativeUnretainedPublicTransform k S κ L first next decode (fun _ => request)
  let p : NativeSourceKetHistory n k := Finsupp.single (history,ψ) 1
  let ρ := Finsupp.single history (Matrix.vecMulVec ψ (star ψ))
  calc
    _ = D (nativeSourceKetDensity n k (K p)) := nativeSourceLabelKetDensity_eq n k (K p)
    _ = D (U (nativeSourceKetDensity n k p)) := congrArg D
      (nativeSourceKetDensity_unretained k S κ L first next decode (fun _ => request) p)
    _ = D (U ρ) := congrArg (fun y => D (U y)) (cvqcPrivate24_nativeSourceKetDensity_one k history ψ)
    _ = _ := nativeSourceUnretainedLogged_average k S κ L first next decode request setup history ψ T e hLabel hKet

/-- The real retained phase uses the original decoded label and
reserved second response, with every cipher weight retained. -/
theorem nativeSourceRealLogged_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits (first k).outW.length × Qubits (next k).outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      preparationBits (oldSourceLabel S κ L (first k) (axes k) decode (a.1,a.2,u)))
    (hKet : ∀ a u raw, let msg := (nativeSourceOriginalPacket S κ L (first k) (preparationQuestion 9 (axes k)) (a.1,a.2,u)).1
      (T a).call.ket (e a (u,raw)) ψ = Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
        (nativeSourceFixedAttemptKet (first k) (next k) msg [] (u,raw) ψ)) :
    let choose := nativeWindowChoice reference decode anchor (fun i _ => axes i)
    let K := nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k)
    let B := nativeSourceSecondKetStep k (next k) (anchor k)
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (B (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun labels raw => labels++[(T a).label ((T a).call.record raw)]) x := by
  intro choose K B x
  let D := nativeSourceLabelDensity n (k+1)
  let U := nativeSourcePublicTransform S κ L first next choose k
  let F := nativeRetainedSecondTransform k (next k) (anchor k)
  let p : NativeSourceKetHistory n k := Finsupp.single (history,ψ) 1
  let ρ := Finsupp.single history (Matrix.vecMulVec ψ (star ψ))
  calc
    _ = D (nativeSourceKetDensity n (k+1) (B (K p))) := nativeSourceLabelKetDensity_eq n (k+1) (B (K p))
    _ = D (F (nativeSourceKetDensity n (k+1) (K p))) := congrArg D
      (nativeSourceKetDensity_second k (next k) (anchor k) (K p))
    _ = D (F (U (nativeSourceKetDensity n k p))) := congrArg (fun y => D (F y))
      (nativeSourceKetDensity_preparation k S κ L first next choose p)
    _ = D (F (U ρ)) := congrArg (fun y => D (F (U y))) (cvqcPrivate24_nativeSourceKetDensity_one k history ψ)
    _ = _ := nativeSourceRealRetained_average S κ L k first next anchor axes reference decode history ψ T e hLabel hKet

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceReconstructedLoggedPaths


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private theorem cvqcPrivate25_nativeSourceReconstructedPhaseKet_apply {n κ L bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (coins : RSPAttemptCoins S κ L bits) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeSourceReconstructedPhaseKet first next anchor axes decode coins pair z tail ψ u v raw =
      let θ := runLayered tail
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
          retainedLayoutBasis n)
      nativeMarkedSecondLinear next anchor [] raw (retainedRecordedKet v θ ∘ retainedLayoutBasis n) := rfl

private theorem cvqcPrivate25_nativeSourceReconstructedBeforeKet_apply {n κ L : ℕ} (S : QFHEScheme)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (v : Qubits 9) (ψ : QState n) :
    nativeSourceReconstructedBeforeKet S κ L first next anchor axes decode pair z tail r v ψ =
      let θ := runLayered tail
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)
      retainedRecordedKet v θ ∘ retainedLayoutBasis n := rfl

private theorem cvqcPrivate25_nativeSourceReconstructedSectionRecord {n κ L bits : ℕ} {S : QFHEScheme}
    (first : RoundStep n) (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L)
    (u : Qubits first.outW.length) :
    (((rspAttemptCoinsFromSections setup a).keygen,(rspAttemptCoinsFromSections setup a).encrypt,u) :
      SourceRecord S κ L first) = (a.1,a.2,u) := rfl

private theorem cvqcPrivate25_nativeSourceReconstructedPhaseOutput_apply {n κ L : ℕ} (S : QFHEScheme)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (v : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail r v raw ψ =
      let θ := runLayered tail
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)
      nativeMarkedSecondLinear next anchor [] raw (retainedRecordedKet v θ ∘ retainedLayoutBasis n) :=
  congrArg (fun χ : QState (regularTagWidth n) => nativeMarkedSecondLinear next anchor [] raw χ)
    (cvqcPrivate25_nativeSourceReconstructedBeforeKet_apply S first next anchor axes decode r pair z tail v ψ)

/-- The physical reconstructed compiler's ket is the same reserved
reply used by the retained density, with its cipher coins split out. -/
theorem nativeSourceReconstructedCompiledKet_eq {n κ L bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n))
    (r : Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) (ψ : QState n) :
    nativeSourceReconstructedPhaseKet first next anchor axes decode (rspAttemptCoinsFromSections setup a)
      pair z tail ψ r.1 r.2.1 r.2.2 =
      nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail
        (a.1,a.2,r.1) r.2.1 r.2.2 ψ := by
  let c := rspAttemptCoinsFromSections setup a
  let replay (row : SourceRecord S κ L first) :=
    let θ := runLayered tail
      (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z row ψ ∘ retainedLayoutBasis n)
    nativeMarkedSecondLinear next anchor [] r.2.2 (retainedRecordedKet r.2.1 θ ∘ retainedLayoutBasis n)
  have hLeft : nativeSourceReconstructedPhaseKet first next anchor axes decode c pair z tail ψ r.1 r.2.1 r.2.2 =
      replay (c.keygen,c.encrypt,r.1) :=
    cvqcPrivate25_nativeSourceReconstructedPhaseKet_apply first next anchor axes decode c pair z tail r.1 r.2.1 r.2.2 ψ
  have hRow : replay (c.keygen,c.encrypt,r.1) = replay (a.1,a.2,r.1) :=
    congrArg replay (cvqcPrivate25_nativeSourceReconstructedSectionRecord first setup a r.1)
  have hRight : nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail
      (a.1,a.2,r.1) r.2.1 r.2.2 ψ = replay (a.1,a.2,r.1) :=
    cvqcPrivate25_nativeSourceReconstructedPhaseOutput_apply S first next anchor axes decode (a.1,a.2,r.1) pair z tail r.2.1 r.2.2 ψ
  exact hLeft.trans (hRow.trans hRight.symm)

/-- The same protected raw branch labels are read after the original
reserved response of the guarded reconstructed circuit. -/
theorem nativeSourceReconstructedLogged_average {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (question : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth (nativeSourceWidth n k)))
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a r, (T a).label ((T a).call.record (e a r)) = r.2.1)
    (hKet : ∀ a r, (T a).call.ket (e a r) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
      nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail (a.1,a.2,r.1) r.2.1 r.2.2 ψ) :
    let branches := nativeSourceReconstructedBranches S κ L first next anchor axes question decode pair z tail ψ
    let x := Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))
    branches.density Finset.univ next anchor labels =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) x := by
  intro branches x
  have h := nativeSourceReconstructedBranches_density_eq k S κ L first next anchor axes question decode pair z tail labels ψ
  exact h.trans (nativeSourceReconstructedPhase_average k S κ L first next anchor axes decode pair z tail labels ψ T e hLabel hKet)

/-- The original reconstructed phase and its reserved reply equal the
average of the guarded circuits on the original prepared question. -/
theorem nativeSourceReconstructedLogged_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a r, (T a).label ((T a).call.record (e a r)) = r.2.1)
    (hKet : ∀ a r, (T a).call.ket (e a r) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
      nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z
        (reconstructionCircuit (retainedLabelLayout (nativeSourceWidth n k)) axes) (a.1,a.2,r.1) r.2.1 r.2.2 ψ) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,true),pair) z
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) x := by
  intro choose K x
  have h := nativeSourceReconstructedPhase_paths k S κ L first next anchor axes reference decode pair z history ψ
  exact h.trans (nativeSourceReconstructedLogged_average k S κ L first next anchor axes (preparationQuestion 9 axes)
    decode pair z (reconstructionCircuit (retainedLabelLayout (nativeSourceWidth n k)) axes)
    (nativeSourceLabels history) ψ T e hLabel hKet)

/-- The forced-axis phase preserves the original probability of each
independent twist and axis choice and keeps its two actual replies in
the selected guarded call. -/
theorem nativeSourceForcedLogged_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (i : Fin 19) (side : Bool) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : (Qubits i.val × SourceAxisRequest) → RSPAttemptCipherCoins S κ L →
      NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ w a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T w a).call.Report)
    (hLabel : ∀ w a r, (T w a).label ((T w a).call.record (e w a r)) = r.2.1)
    (hKet : ∀ (w : Qubits i.val × SourceAxisRequest) a r,
      (T w a).call.ket (e w a r) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
        nativeSourceReconstructedPhaseOutput S κ L first next anchor (forcedSourceAxes i w.2) decode
          pair z (defectRecordedTail (nativeSourceWidth n k) axes i side w.1) (a.1,a.2,r.1) r.2.1 r.2.2 ψ) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((some i,side),pair) z
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ w : Qubits i.val × SourceAxisRequest, ∑ a : RSPAttemptCipherCoins S κ L,
        nativeSourceRetainedAdviceWeight S κ L (.inr (((some i,side),pair),z)) • (T w a).call.publicDensityStep
          (fun prev raw => prev ++ [(T w a).label ((T w a).call.record raw)]) x := by
  intro choose K x
  let f : SourcePhysicalPhaseMode := .inr (((some i,side),pair),z)
  have h := nativeSourceForcedPhase_labelPaths k S κ L first next anchor axes reference decode i side pair z history ψ
  refine h.trans (Finset.sum_congr rfl fun w _ => ?_)
  have hAt := nativeSourceReconstructedLogged_average k S κ L first next anchor (forcedSourceAxes i w.2)
    (forcedSourceQuestion i w.2) decode pair z (defectRecordedTail (nativeSourceWidth n k) axes i side w.1)
    (nativeSourceLabels history) ψ (T w) (e w) (hLabel w) (hKet w)
  refine (congrArg (fun V => nativeSourceRetainedExtraWeight f • V) hAt).trans ?_
  simp only [Finset.smul_sum,smul_smul,nativeSourceRetainedAdviceWeight,mul_comm (nativeSourceRetainedExtraWeight f)]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSavedLoggedPaths


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
private theorem cvqcPrivate26_nativeSourceSavedPhaseKet_apply {n κ L bits : ℕ} {S : QFHEScheme} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) (u : Qubits first.outW.length)
    (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeSourceSavedPhaseKet first next anchor axes decode coins pair z tail u raw ψ =
      nativeMarkedSecondLinear next anchor [] raw (runLayered tail
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
          retainedLayoutBasis n)) := rfl

private theorem cvqcPrivate26_nativeSourceSavedPhaseOutput_apply {n κ L : ℕ} (S : QFHEScheme) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (pair : Fin 3) (z : Fin 4) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeMarkedSecondLinear next anchor [] raw
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n) =
      nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z r raw ψ := rfl

private theorem cvqcPrivate26_nativeSourceEmptyWord_run {n : ℕ} (φ : QState n) : runLayered [] φ = φ := rfl

private theorem cvqcPrivate26_nativeSourceSectionRecord {n κ L bits : ℕ} {S : QFHEScheme} (first : RoundStep n) (setup : RSPAttemptSetupCoins bits)
    (a : RSPAttemptCipherCoins S κ L) (u : Qubits first.outW.length) :
    (((rspAttemptCoinsFromSections setup a).keygen,(rspAttemptCoinsFromSections setup a).encrypt,u) : SourceRecord S κ L first) =
      (a.1,a.2,u) := rfl

private theorem cvqcPrivate26_nativeSourceSavedCompiledKet_eq {n κ L bits : ℕ} {S : QFHEScheme} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L)
    (pair : Fin 3) (z : Fin 4) (u : Qubits first.outW.length) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeSourceSavedPhaseKet first next anchor axes decode (rspAttemptCoinsFromSections setup a) pair z [] u raw ψ =
      nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z (a.1,a.2,u) raw ψ := by
  rw [cvqcPrivate26_nativeSourceSavedPhaseKet_apply,cvqcPrivate26_nativeSourceSectionRecord first setup a u,cvqcPrivate26_nativeSourceEmptyWord_run,cvqcPrivate26_nativeSourceSavedPhaseOutput_apply]

/-- The actual saved phase at a retained position is the original
cipher average of its canonically compiled guarded native calls. -/
theorem nativeSourceSavedLogged_labelPaths {n bits tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (setup : RSPAttemptSetupCoins bits) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      preparationBits (oldSourceLabel S κ L first axes decode (a.1,a.2,u)))
    (hKet : ∀ a u raw, (T a).call.ket (e a (u,raw)) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
      nativeSourceSavedPhaseKet first next anchor axes decode (rspAttemptCoinsFromSections setup a) pair z [] u raw ψ) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,false),pair) z
    let labels := nativeSourceLabels history
    let x := Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) x := by
  intro choose K labels x
  have h := nativeSourceSavedPhase_paths k S κ L first next anchor axes reference decode pair z history ψ
  have hDensity := nativeSourceSavedPhaseBranches_density_eq k S κ L first next anchor axes decode pair z labels ψ
  refine h.trans (hDensity.trans (nativeSourceSavedPhase_average k S κ L first next anchor axes decode pair z labels ψ T e hLabel ?_))
  intro a u raw
  have hEq := cvqcPrivate26_nativeSourceSavedCompiledKet_eq first next anchor axes decode setup a pair z u raw ψ
  exact (hKet a u raw).trans (congrArg (fun χ => (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ • χ) hEq)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSelectedClockDensity


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Reindexing the scratch tape changes neither the live label
density map nor the physical gate count. -/
theorem NativeSourceLoggedCall.withTapeWidth_labelStep {a b tape tape' : ℕ} (T : NativeSourceLoggedCall a b tape)
    (e : tape = tape') :
    (T.withTapeWidth e).labelStep = T.labelStep := by
  subst tape'
  rfl

theorem NativeSourceLoggedCall.withTapeWidth_numInstr {a b tape tape' : ℕ} (T : NativeSourceLoggedCall a b tape)
    (e : tape = tape') :
    numInstr (T.withTapeWidth e).call.circuit = numInstr T.call.circuit := by
  subst tape'
  rfl

theorem NativeSourceLoggedCall.withOutputWidth_numInstr {a b b' tape : ℕ} (T : NativeSourceLoggedCall a b tape)
    (e : b = b') :
    numInstr (T.withOutputWidth e).call.circuit = numInstr T.call.circuit := by
  subst b'
  rfl

/-- The selected comparison word has the exact original local cipher
average at the reserved reply, on the configured physical tape slice. -/
theorem nativeSourceSelectedClockCall_labelPaths {n tape : ℕ}
    (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (q : Question 9)
    (axes : SourceAxisRequest) (word : PublicSourceResidualWord) (work : ℕ)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := word.circuit (nativeSourceWidth n k) axes
    let K := nativeSourceWordKetStep k S κ L first next anchor axes word q
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    let T (a : RSPAttemptCipherCoins S κ L) :=
      nativeSourceSelectedClockCall first next (nativeSourceSelectedMessage S κ L q a) anchor w work rfl hTape
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).labelStep x := by
  intro w K x T
  have hPoint := nativeSourceSelectedWord_loggedPaths k S κ L first next anchor q axes word work history ψ
  have hMap (a : RSPAttemptCipherCoins S κ L) : (T a).labelStep =
      (nativeSourceRetainedWordLoggedCall first next (nativeSourceSelectedMessage S κ L q a) anchor w work).labelStep := by
    subst tape
    rfl
  exact hPoint.trans (Finset.sum_congr rfl fun a _ =>
    congrArg (fun C => nativeSourceCipherWeight S κ L • C x) (hMap a).symm)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFixedClockStages


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- A family of original source stage circuits with one advice type
and one allocated local tape. Both its actual gates and its physical
flag count are accounted for at the stage. -/
structure NativeSourceClockStageFamily (n : ℕ) (W : RSPKeepWindows) (i : Fin W.tagged.length)
    (Advice : Type*) (gateLimit : ℕ) where
  width : ℕ
  run : Advice → NativeSourceLoggedCall
    (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
    (nativeSourceWidth n (nativeSourceAttemptRank W (i.val+1))) width
  input_chart : ∀ a, (run a).call.input.trans (nativeSourceAttemptChart n W (i.val+1)) = nativeSourceAttemptChart n W i.val
  gates_le : ∀ a, numInstr (run a).call.circuit ≤ gateLimit
  tests_le : ∀ a, (run a).tests.length ≤ 2

private theorem cvqcPrivate28_nativeSourceSelectedStage_input {n : ℕ} (W : RSPKeepWindows) (cut : Fin W.tagged.length)
    (hTag : (W.tagged.get cut).2 = true)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank W cut.val)))
    (anchor : Fin 9) (work tape : ℕ)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape) :
    let rank := nativeSourceAttemptRank W
    let hOut : regularTagWidth (nativeSourceWidth n (rank cut.val)) = nativeSourceWidth n (rank (cut.val+1)) :=
      congrArg (nativeSourceWidth n) (show rank cut.val+1 = rank (cut.val+1) by
        unfold rank
        rw [nativeSourceAttemptRank_succ,hTag]
        rfl)
    let T := nativeSourceSelectedClockCall first next [] anchor [] work hOut hTape
    T.call.input.trans (nativeSourceAttemptChart n W (cut.val+1)) = nativeSourceAttemptChart n W cut.val := by
  intro rank hOut T
  let L := nativeSourceRetainedWordLoggedCall first next [] anchor [] work
  have hInput : L.call.input = regularTagInputWire _ := rfl
  have hTapeInput := ((L.withOutputWidth hOut).withTapeWidth_static hTape).2.1
  change T.call.input = (L.withOutputWidth hOut).call.input at hTapeInput
  rw [hTapeInput]
  exact nativeSourceAttemptLogged_growing W cut hTag L hInput

/-- Assemble the actual fixed comparison clock with the selected cut
and every other source stage in its own original position. -/
theorem nativeSourceFixedClockStages {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
    (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode) (bound : ℕ)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank W cut.val)))
    (anchor : Fin 9) (work : ℕ)
    (other : ∀ i : {i : Fin W.tagged.length // i ≠ cut},
      NativeSourceClockStageFamily n W i.val (NativeSourceAttemptAdvice S κ L (mode i.val)) bound)
    (hCutSize : numInstr (nativeSourceRetainedWordLoggedCall first next [] anchor [] work).call.circuit ≤ bound) :
    let rank := nativeSourceAttemptRank W
    let live j := nativeSourceWidth n (rank j)
    let oldWidth := nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work
    let width (i : Fin W.tagged.length) := if hi : i = cut then oldWidth else (other ⟨i,hi⟩).width
    let hOut : regularTagWidth (live cut.val) = live (cut.val+1) :=
      congrArg (nativeSourceWidth n) (show rank cut.val+1 = rank (cut.val+1) by
        unfold rank
        rw [nativeSourceAttemptRank_succ,hTag]
        rfl)
    let hTape : oldWidth = width cut := by simp only [width,dif_pos (show cut = cut from rfl)]
    let base := nativeSourceSelectedClockCall first next [] anchor [] work hOut hTape
    let tail (i : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode i.val)) :
        NativeSourceLoggedCall (live i.val.val) (live (i.val.val+1)) (width i.val) :=
      ((other i).run a).withTapeWidth (by unfold width; rw [dif_neg i.property])
    let T (rest : NativeSourceUnchallengedAdvice S κ L cut mode) :
        ∀ i : Fin W.tagged.length, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i) :=
      nativeSourceChallengeAdviceBase S κ L cut mode base tail rest
    (∀ rest, T rest cut = base) ∧
    (∀ rest (i : {i : Fin W.tagged.length // i ≠ cut}), T rest i.val = tail i (rest i)) ∧
    (∀ rest i, ((T rest i).call.input).trans (nativeSourceAttemptChart n W (i.val+1)) = nativeSourceAttemptChart n W i.val) ∧
    (∀ rest i, numInstr (T rest i).call.circuit ≤ bound) ∧
    ∀ rest i, (T rest i).tests.length ≤ 2 := by
  intro rank live oldWidth width hOut hTape base tail T
  let A (i : Fin W.tagged.length) := NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i)
  have hBase (rest : NativeSourceUnchallengedAdvice S κ L cut mode) :
      T rest cut = base ∧ ∀ i : {i : Fin W.tagged.length // i ≠ cut}, T rest i.val = tail i (rest i) :=
    nativeSourceChallengeAdviceBase_spec (A := A) S κ L cut mode base tail rest
  have hStatic (i : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode i.val)) :=
    ((other i).run a).withTapeWidth_static (show (other i).width = width i.val by unfold width; rw [dif_neg i.property])
  refine ⟨fun rest => (hBase rest).1,fun rest => (hBase rest).2,?_,?_,?_⟩
  · intro rest i
    by_cases hi : i = cut
    · subst i
      rw [(hBase rest).1]
      exact cvqcPrivate28_nativeSourceSelectedStage_input W cut hTag first next anchor work (width cut) hTape
    · let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hi⟩
      rw [(hBase rest).2 j]
      have hEq : (tail j (rest j)).call.input = ((other j).run (rest j)).call.input := (hStatic j (rest j)).2.1
      rw [hEq]
      exact (other j).input_chart (rest j)
  · intro rest i
    by_cases hi : i = cut
    · subst i
      rw [(hBase rest).1]
      change numInstr (((nativeSourceRetainedWordLoggedCall first next [] anchor [] work).withOutputWidth hOut).withTapeWidth
        hTape).call.circuit ≤ bound
      rwa [NativeSourceLoggedCall.withTapeWidth_numInstr,NativeSourceLoggedCall.withOutputWidth_numInstr]
    · let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hi⟩
      rw [(hBase rest).2 j]
      exact (NativeSourceLoggedCall.withTapeWidth_numInstr ((other j).run (rest j)) _).le.trans
        ((other j).gates_le (rest j))
  · intro rest i
    by_cases hi : i = cut
    · subst i
      rw [(hBase rest).1]
      unfold base nativeSourceSelectedClockCall
      rw [((nativeSourceRetainedWordLoggedCall first next [] anchor [] work).withOutputWidth hOut).withTapeWidth_static hTape |>.2.2.2,
        List.length_map,NativeSourceLoggedCall.withOutputWidth_tests]
      exact Nat.zero_le 2
    · let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hi⟩
      rw [(hBase rest).2 j]
      have hLen : (tail j (rest j)).tests.length = ((other j).run (rest j)).tests.length :=
        (congrArg List.length (hStatic j (rest j)).2.2.2).trans (List.length_map _)
      exact hLen.le.trans ((other j).tests_le (rest j))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceIdealClockCall


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativePauliTag
open scoped Classical

private theorem cvqcPrivate29_sourceIdealWord_numInstr {n : ℕ} (axes : SourceAxisRequest) (twirl : IdealTwirlCoins) :
    numInstr (nativeIdealTwirlWord n twirl++reconstructionCircuit (retainedLabelLayout n) axes) ≤ 48904 := by
  have hAppend (U W : Layered (regularTagWidth n)) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
  let j : Fin 19 := ⟨18,by decide⟩
  have hTwirl : numInstr (nativeTwirlPrefixWord n 18 twirl.2) ≤ 133 := by
    simpa only [nativeTwirlOuterWord,Bool.false_eq_true,if_false,List.nil_append,j] using
      nativeTwirlOuterWord_size n j false twirl.2
  have hBit : numInstr (if twirl.1 then bitPhaseWord (retainedFlagWire n) else []) ≤ 2 := by
    cases twirl.1 <;> simp [bitPhaseWord,numInstr]
  have hReconstruct := reconstructionCircuit_size_le (retainedLabelLayout n) axes
  rw [nativeIdealTwirlWord,hAppend,hAppend]
  omega

/-- The ideal retained stage uses the same physical ports for every
original ciphertext and its own independently sampled twirl. -/
noncomputable def nativeSourceIdealClockCall {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9) (work : ℕ)
    (a : NativeSourceRetainedAdvice S κ L (.inl false)) :
    NativeSourceLoggedCall n (regularTagWidth n)
      (nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work) :=
  nativeSourceRetainedWordLoggedCall first next (nativeSourceSelectedMessage S κ L reference a.1) anchor
    (nativeIdealTwirlWord n a.2++reconstructionCircuit (retainedLabelLayout n) axes) work

/-- The full retained call pays for its original replies and the
supplied physical word, including the reserved response loader. -/
theorem nativeSourceRetainedWordLoggedCall_resources {n : ℕ}
    (first next : RoundStep n) (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ) :
    let T := nativeSourceRetainedWordLoggedCall first next message anchor word work
    let second := reentryResponseStep next anchor []
    T.call.input = regularTagInputWire n ∧ T.tests = [] ∧
      numInstr T.call.circuit ≤ n+numInstr first.circ+first.outW.length+
        (numInstr (nativeMarkedExtraction next anchor)+numInstr word+18+regularTagWidth n+numInstr second.circ+second.outW.length) := by
  intro T second
  refine ⟨rfl,rfl,?_⟩
  let r := first.outW.length
  let s := second.outW.length
  let F := nativeSourceAttemptFirstRaw r s work
  let A := nativeSourceAttemptAnswer r s work
  let R := nativeSourceAttemptSecondRaw r s work
  let tape := nativeSourceAttemptTapeWidth r s work
  change numInstr (nativeSourceCanonicalRetainedCall first next message anchor word work).circuit ≤ _
  rw [nativeSourceCanonicalRetainedCall_circuit]
  change numInstr (nativeSourceTapeFixedRetainedWord first next message anchor word F A R) ≤ _
  have hAppend {u : ℕ} (U W : Layered u) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
  have hFirst := nativeSourceFixedReply_size first message F
  have hMove := nativeSourceTapeReentry_move_size (n := n) A
  have hReply := nativeSourceFixedReply_size second [] R
  simp only [nativeSourceTapeFixedRetainedWord,nativeSourceTapeRetainedWord,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
  change numInstr (nativeSourceFixedReply first message F) +
    (numInstr (nativeMarkedExtraction next anchor)+numInstr word+
      (numInstr (nativeSourceTapeReentryLayout n tape A).moveLabel+numInstr (nativeSourceFixedReply second [] R))) ≤ _
  change numInstr (nativeSourceTapeReentryLayout n tape A).moveLabel ≤ 18 at hMove
  omega

theorem nativeSourceIdealClockCall_resources {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9) (work : ℕ)
    (a : NativeSourceRetainedAdvice S κ L (.inl false)) :
    let T := nativeSourceIdealClockCall S κ L first next anchor axes reference work a
    let second := reentryResponseStep next anchor []
    T.call.input = regularTagInputWire n ∧ T.tests = [] ∧
      numInstr T.call.circuit ≤ n+numInstr first.circ+first.outW.length+
        (numInstr (nativeMarkedExtraction next anchor)+48904+18+regularTagWidth n+numInstr second.circ+second.outW.length) := by
  intro T second
  let message := nativeSourceSelectedMessage S κ L reference a.1
  let word := nativeIdealTwirlWord n a.2++reconstructionCircuit (retainedLabelLayout n) axes
  obtain ⟨hInput,hTests,hSize⟩ := nativeSourceRetainedWordLoggedCall_resources first next message anchor word work
  have hWord : numInstr word ≤ 48904 := cvqcPrivate29_sourceIdealWord_numInstr (n := n) axes a.2
  change numInstr (nativeSourceRetainedWordLoggedCall first next message anchor word work).call.circuit ≤
    n+numInstr first.circ+first.outW.length+
      (numInstr (nativeMarkedExtraction next anchor)+numInstr word+18+regularTagWidth n+numInstr second.circ+second.outW.length) at hSize
  exact ⟨hInput,hTests,hSize.trans (by omega)⟩

end QSampVerif.HNTest.NativeLabel

end


