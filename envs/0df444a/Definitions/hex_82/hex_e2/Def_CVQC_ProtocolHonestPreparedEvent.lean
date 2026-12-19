-- Prove2me | Definitions.hex_82.hex_e2.Def_CVQC_ProtocolHonestPreparedEvent
-- name    : CVQC_ProtocolHonestPreparedEvent
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T03:54:10.767582+00:00
-- url     : https://prove2.me/theorems/82e28964-b2bf-50a4-aaed-d99300d8700d
-- title:
--   Honest Prepared Event
-- statement:
--   The native suffix law provides the honest output-event bound on each fixed later private tape.
--
--   [Formal source for Honest Prepared Event.](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestPreparedEvent.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestPreparedEvent.lean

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

import Definitions.hex_c1.hex_d4.Def_CVQC_ProtocolPreparedFinishRuntime
import Definitions.hex_b4.hex_8a.Def_CVQC_Protocol_2404059541

set_option Elab.async false

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestPreparedEvent


set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram
open RSPMBQCSharedReplay IndependentEnsembleHybrid NativeRoundSerializer TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale

noncomputable section

attribute [local irreducible] NativeFixedTranscript.Path

/-- The genuine post-copy suffix applies the compiled output law on each
accepted compact branch placed on the original preparation core. -/
def ProtocolCompactNativeBranchLaw (S : QFHEScheme) (p : RSPPublicSetup) [NeZero p.side]
    (front V : ClassicalVerifier) (x later key mask : Str) (plans : List MBQCCopyPlan)
    (honest : Prover) (rounds : ℕ) (event : Finset Str)
    (embed : QState (compactMBQCProver (dimensions plans)).n → QState honest.n) (probability : ℝ) : Prop :=
  let m := mbqcPlanVertices plans
  let r := p.side
  ∀ (axes : Fin (r*r) → Fin 9 → Axis),
    (∀ i : Fin (r*r), ∃ c : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis c) →
    ∀ (bits : Fin (r*r) → Qubits 9) (raw : Str)
      (a : Path (compactMBQCProver (dimensions plans)) 0 (compactMBQCProver (dimensions plans)).steps.length),
      let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
      let keys := rspMBQCKeyList log m key
      let branch := retainedCanonicalCopyBranch plans front x key mask axes bits a
      raw.length = (CanonicalMBQC.tag r (dimensions plans)).outW.length →
      rspTagReplyAccepted r log raw = true →
      validateCopies plans 0 keys mask front x branch.1 = true →
      ∀ tape hist,
        ProtocolPreparedFinishHistory S p front V x later (List.ofFn fun i => (axes i,bits i))
          (protocolFinishRaw (V.msgBound x) (([],raw)::branch.1)) (tape,hist) →
        runFrom (party (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
          (fun tr => acceptedEvent (V.output (V.view x tape tr)) event)) honest (some [true])
          (front.rounds x+1) rounds hist (embed branch.2) = probability * bornWeight branch.2

/-- The original fixed-tape native branch law gives the honest output
event bound conditional on its unchanged later private tape. -/
theorem protocolHonestPreparedEvent_tape_lower
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCapEq : V.msgBound = front.msgBound)
    {sourceFn tagFn decode : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (hCompiler : SourceCompilerCorrect S sourceFn) (hTag : RoutedTagCompilerCorrect tagFn)
    (hPrep : Pprep = protocolPreparationFrontProver B M family hCircuit)
    (hBase : ∀ lam C, physicalBase (commonInput lam C) =
      unary (routedComputationBase M.toTM2ComputableAux (protocolPreparationFrontSchedule B M family hCircuit lam C)))
    (hNative : ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep D)
    (lam : ℕ) (C : TargetCircuit) (referenceTape : Str) (event : Finset Str)
    (hNext : ∀ tape (tr : Transcript), let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAccept : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hClock : V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε : ε < (1/512 : ℝ)) (hSmall : protocolPreparationError lam C ε ≤ 1)
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε) :
    let x := commonInput lam C
    let src := family lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length referenceTape
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop w
    let key := mbqcKeyTape referenceTape w m
    let mask := mbqcMaskTape referenceTape w m
    let A := M.toTM2ComputableAux
    let hK : 11 ≤ src.circuit.k := (congrArg COCircuit.k (hCircuit lam C)).ge
    let d := rspPublicRoutedSchedule B M src p.side N hK
    let hp := protocolPreparationFrontSetup_valid src b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
    ∀ (hM : m ≤ p.side*p.side) (_hCap : 1 ≤ front.msgBound x) (_hCols : ∀ i : Fin copies.length, 0 < copies[i].2),
      let hData := rspPublicRoutedSchedule_data_fit B M src p.side N hK copies hM
      let prep := routedSourceMBQCProver A d copies hData
      let placed := mbqcSplitPlacement m (routedComputationBase A d) (d.tag.width A)
        (routedComputationBase_fits A d copies hData) le_rfl
      let gates := protocolFourGateSlots lam C
      let reports := protocolFourReportSlots lam C
      let rounds := protocolThroughTargetRounds lam C
      let bounds := sharedEvalBounds D prep.n gates reports
      let honest := appendSharedPipeline D.toTM2ComputableAux prep.appendDisclosure bounds rfl rounds
      let work := rounds*(bounds.width D.toTM2ComputableAux-bounds.data)
      let original := appendSharedPipeline D.toTM2ComputableAux (Pprep lam C).appendDisclosure
        (sharedEvalBounds D (Pprep lam C).n gates reports) rfl rounds
      let embed (ψ : QState P.n) := appendZeroState (placeZeroSpectators placed ψ) work
      let ideal := ∑ s ∈ event, compiledTargetLaw lam C (some s)
      ProtocolCompactNativeBranchLaw S p front V x later key mask plans honest rounds event embed ideal →
      ideal-protocolPreparationError lam C ε ≤
        rspFairAverage (fun seed : Qubits w => protocolTapeEvent V original x (List.ofFn seed++later) event) := by
  intro x src plans copies m P p N w later key mask A hK d hp hM hCap hCols hData prep placed gates reports rounds
    bounds honest work original embed ideal hHonest
  let _ : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
  obtain ⟨finish,hEffect,hLaw,hMass⟩ := protocolPreparedFinish_runtime hFront hCapEq B M D hCircuit hTag hPrep hBase
    hNative lam C referenceTape event hNext hAccept hClock hM
  have hIdeal := protocolCanonicalFinish_effect_ideal hFront hCapEq lam C referenceTape ε hε₀ hε hSmall hCorrect
    honest rounds event ideal hM hCap hCols embed finish hLaw hHonest
  exact protocolHonestRetainedEvent_tape_lower hFront B M hCompiler lam C referenceTape original event ε hε₀ hCorrect
    hM finish hEffect (fun axes hAxes => (hIdeal axes hAxes).ge) hMass

end

end QSampVerif.HNTest.NativeMeasurement

end


