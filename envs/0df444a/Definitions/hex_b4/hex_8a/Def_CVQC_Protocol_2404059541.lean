-- Prove2me | Definitions.hex_b4.hex_8a.Def_CVQC_Protocol_2404059541
-- name    : CVQC_Protocol_2404059541
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:41:15.045666+00:00
-- url     : https://prove2.me/theorems/b48aeeed-8ef9-5798-9dcf-8ba4e96d43bf
-- title:
--   Canonical Finish Ideal
-- statement:
--   - **Canonical Finish Ideal.** One original compact copy path from its keyed ideal Bell input.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCanonicalFinishIdeal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCanonicalFinishIdeal.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCanonicalFinishIdeal.lean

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

import Definitions.hex_46.hex_a6.Def_CVQC_Protocol_a3b1d4b908
import Definitions.hex_aa.hex_fb.Def_CVQC_Protocol_f4cba93cb0



set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram HonestSourceEval
open RSPMBQCSharedReplay IndependentEnsembleHybrid
open scoped Classical Matrix

attribute [local irreducible] protocolScale

noncomputable section

/-- One original compact copy path from its keyed ideal Bell input. -/
def retainedCanonicalCopyBranch {r : ℕ} [NeZero r] (plans : List MBQCCopyPlan)
    (front : ClassicalVerifier) (x keyTape maskTape : Str)
    (axes : Fin (r*r) → Fin 9 → Axis) (bits : Fin (r*r) → Qubits 9)
    (a : Path (compactMBQCProver (dimensions plans)) 0 (compactMBQCProver (dimensions plans)).steps.length) :
    Transcript × QState (compactMBQCProver (dimensions plans)).n :=
  let P := compactMBQCProver (dimensions plans)
  let m := mbqcPlanVertices plans
  let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
  let keys := rspMBQCKeyList log m keyTape
  let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
  adaptivePath P (retainedNext plans keys maskTape front x) 0 P.steps.length a [] initial

attribute [local irreducible] NativeFixedTranscript.Path

/-- The native honest suffix law on the original prepared computation
branches gives the ideal retained output effect. The accepted histories
are realized with the prescribed original later private tape. -/
theorem protocolCanonicalFinish_effect_ideal
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε : ε < (1/512 : ℝ)) (hSmall : protocolPreparationError lam C ε ≤ 1)
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε)
    (Q : Prover) (rounds : ℕ) (event : Finset Str) (probability : ℝ) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length referenceTape
    let copies := dimensions plans
    let P := compactMBQCProver copies
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let m := mbqcPlanVertices plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop sourceBits
    let keyTape := mbqcKeyTape referenceTape sourceBits m
    let maskTape := mbqcMaskTape referenceTape sourceBits m
    letI : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (hM : m ≤ r*r) (_hCapPos : 1 ≤ front.msgBound x) (_hCols : ∀ i : Fin copies.length, 0 < copies[i].2)
      (embedInput : QState P.n → QState Q.n)
      (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) →
        Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ),
      let next (tape : Str) (hist : Transcript) := (V.next (V.view x tape hist)).take (V.msgBound x)
      let accept (tape : Str) (hist : Transcript) := acceptedEvent (V.output (V.view x tape hist)) event
      let ready (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9) (rel : Transcript)
          (tape : Str) (hist : Transcript) :=
        ProtocolPreparedFinishHistory S p front V x later (List.ofFn fun i => (axes i,labels i))
          (protocolFinishRaw (V.msgBound x) rel) (tape,hist)
      let value (tape : Str) (hist : Transcript) (ψ : QState P.n) :=
        runFrom (party (next tape) (accept tape)) Q (some [true]) (front.rounds x+1) rounds hist (embedInput ψ)
      (∀ axes labels rel tape hist, ready axes labels rel tape hist → ∀ ψ : QState P.n,
        value tape hist ψ = (finish axes labels rel * Matrix.vecMulVec ψ (star ψ)).trace.re) →
      (∀ (axes : Fin (r*r) → Fin 9 → Axis),
        (∀ i : Fin (r*r), ∃ θ : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis θ) →
        ∀ (bits : Fin (r*r) → Qubits 9) (raw : Str)
          (a : Path (compactMBQCProver (dimensions plans)) 0 (compactMBQCProver (dimensions plans)).steps.length),
          let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
          let keys := rspMBQCKeyList log m keyTape
          let branch := retainedCanonicalCopyBranch plans front x keyTape maskTape axes bits a
          raw.length = (CanonicalMBQC.tag r copies).outW.length →
          rspTagReplyAccepted r log raw = true →
          validateCopies plans 0 keys maskTape front x branch.1 = true →
          ∀ tape hist, ready axes bits (([],raw)::branch.1) tape hist →
            value tape hist branch.2 = probability * bornWeight branch.2) →
      ∀ axes : Fin (r*r) → Fin 9 → Axis,
        (∀ i : Fin (r*r), ∃ θ : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis θ) →
        (Ensemble.sequence (r*r) (fun i => idealPreparationEnsemble (axes i))).evaluate
          (rspRetainedTest ((mbqcRetainedContinuation plans hM front x keyTape maskTape).effectWithFinal
            (CanonicalMBQC.compactPlacement copies hM) finish) axes) = probability := by
  intro x plans copies P p r m N sourceBits later keyTape maskTape
    hM hCapPos hCols embedInput finish next accept ready value hLaw hHonest axes hAxes
  let _ : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  have hMode (i : Fin m) : ∃ c : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis c := by
    obtain ⟨c,hc⟩ := hAxes (Fin.castLE hM i)
    have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
      rw [mbqcSourceModes_width]
      simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
    have hGet : p.modes.getD (Fin.castLE hM i).val .computational =
        (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational := by
      rw [Fin.val_castLE,show p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) from rfl,
        rspPaddedModes,List.getD_append _ _ _ _ (hArea.symm ▸ i.isLt)]
    exact ⟨c,hc.trans (congrArg (fun mode : RSPComputationMode => mode.axis c) hGet)⟩
  apply retainedController_ideal_compactTerminal plans hM front x keyTape maskTape hCapPos hCols axes hMode finish probability
  intro bits raw log keys initial a branch hRaw hTag hCopy
  have hLen : branch.1.length = P.steps.length := by
    unfold branch
    rw [adaptivePath_eq_replay,List.nil_append,List.length_map,adaptiveRecords_length]
  obtain ⟨tape,hist,hHist⟩ := protocolCanonicalFinishHistory_of_copyTrace hFront
    (V := front) rfl lam C referenceTape ε hε₀ hε hSmall hCorrect hM axes bits raw branch.1 hCols hAxes
    hRaw hLen hTag hCopy
  have hReady : ready axes bits (([],raw)::branch.1) tape hist := by
    unfold ready
    rw [show protocolFinishRaw (V.msgBound x) (([],raw)::branch.1) =
      branch.1.map (fun row => row.2.take (front.msgBound x)) ++ [[]] by rw [hCap]; rfl]
    unfold ProtocolPreparedFinishHistory at hHist ⊢
    rw [hCap]
    exact hHist
  exact (hLaw axes bits _ tape hist hReady branch.2).symm.trans
    (hHonest axes hAxes bits raw a hRaw hTag hCopy tape hist hReady)

end

end QSampVerif.HNTest.NativeMeasurement


