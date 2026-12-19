-- Prove2me | Definitions.hex_2c.hex_b8.Def_CVQC_Protocol_c1decd2f3c
-- name    : CVQC_Protocol_c1decd2f3c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:30:05.885125+00:00
-- url     : https://prove2.me/theorems/2cb8210d-54cd-52aa-b691-969048c5c1db
-- title:
--   Prepared Finish Effect
-- statement:
--   - **Prepared Finish Effect.** The original preparation and disclosure paths that realize given protected labels, private suffix coins, and the subsequent raw replies.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolPreparedFinishEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedFinishEffect.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedFinishEffect.lean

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
import Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d



set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram NativeProgramEncoding TriorthogonalCCZ IndependentEnsembleHybrid
open scoped Matrix Classical MatrixOrder ComplexOrder
attribute [local irreducible] protocolScale

/-- The original preparation and disclosure paths that realize given
protected labels, private suffix coins, and the subsequent raw replies. -/
def ProtocolPreparedFinishHistory (S : QFHEScheme) (p : RSPPublicSetup) (front V : ClassicalVerifier)
    (x later : Str) (labels : List ((Fin 9 → Axis) × Qubits 9)) (raw : List Str) (w : Str × Transcript) : Prop :=
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let start := 2*N+1
  let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) w.1 ((w.2.take start).map fun row => row.2.take (V.msgBound x))
  w.2.length = front.rounds x+1 ∧
    (front.output (front.view x w.1 (w.2.take (front.rounds x)))).isSome = true ∧
    w.1.drop sourceBits = later ∧ log.retainedLabels = labels ∧
    (w.2.drop start).map (fun row => row.2.take (V.msgBound x)) = raw

/-- A compact effect represents the native terminal event on every
original history realizing the same protected labels and reply word. -/
def ProtocolPreparedFinishWitness (S : QFHEScheme) (p : RSPPublicSetup) (front V : ClassicalVerifier)
    (x later : Str) (Q : Prover) (cut rounds : ℕ) {core n r : ℕ} (active : Fin n ↪ Fin core)
    (embedInput : QState core → QState Q.n) (event : Finset Str) (raw : Transcript → List Str) : Prop :=
  ∃ finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits n) (Qubits n) ℂ,
    (∀ axes labels tr, IndependentEnsembleHybrid.IsEffect (finish axes labels tr)) ∧
    ∀ axes labels tr (tape : Str) (history : Transcript),
      ProtocolPreparedFinishHistory S p front V x later (List.ofFn fun i => (axes i,labels i)) (raw tr) (tape,history) →
      ∀ ψ : QState core,
        let next (hist : Transcript) := (V.next (V.view x tape hist)).take (V.msgBound x)
        let accept (hist : Transcript) := acceptedEvent (V.output (V.view x tape hist)) event
        runFrom (party next accept) Q (some [true]) cut rounds history (embedInput ψ) =
          (finish axes labels tr * referenceMarginal active (Matrix.vecMulVec ψ (star ψ))).trace.re

/-- Choose a compact bounded finish effect from a realizing preparation
history. The labels and post-source replies determine its action for
every realizing history and every entangled payload. -/
theorem exists_protocolPreparedFinishEffect
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCallbacks : ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode)
    [∀ k, Fintype (M.tm.Γ k)] (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (P : Prover) (gates reports rounds : ℕ) {n r : ℕ} (active : Fin n ↪ Fin P.n) (event : Finset Str)
    (raw : Transcript → List Str)
    (hDecoder : ∀ (n g m : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      decode (evalProgram n g m E hFit) = rawEvalProgram n g m E hFit) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop sourceBits
    let cut := front.rounds x+1
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    P.steps.length = cut → V.rounds x = cut+rounds →
    ProtocolEvalCommandSpecWith V lam C cut P.n gates reports
      (fun tape _ _ cmd => tape.drop sourceBits = later → cmd.PlacedOn active) →
    ProtocolPreparedFinishWitness S p front V x later Q cut rounds (r := r) active
      (fun ψ => appendZeroState ψ work) event raw := by
  intro x boundary plans p N sourceBits later cut Q work hPrep hRounds hSpec
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  unfold ProtocolPreparedFinishWitness
  let Ready (labels : List ((Fin 9 → Axis) × Qubits 9)) (reply : List Str) (w : Str × Transcript) :=
    ProtocolPreparedFinishHistory S p front V x later labels reply w
  let next (w : Str × Transcript) (hist : Transcript) := (V.next (V.view x w.1 hist)).take (V.msgBound x)
  let accept (w : Str × Transcript) (hist : Transcript) := acceptedEvent (V.output (V.view x w.1 hist)) event
  let value (w : Str × Transcript) (ψ : QState P.n) :=
    runFrom (party (next w) (accept w)) Q (some [true]) cut rounds w.2 (appendZeroState ψ work)
  have existsEffect (labels : List ((Fin 9 → Axis) × Qubits 9)) (reply : List Str)
      (w : Str × Transcript) (hw : Ready labels reply w) :
      ∃ E : Matrix (Qubits n) (Qubits n) ℂ, IndependentEnsembleHybrid.IsEffect E ∧
        ∀ ψ : QState P.n, value w ψ = (E * referenceMarginal active (Matrix.vecMulVec ψ (star ψ))).trace.re := by
    have hLocal : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports
        (fun tape _ _ cmd => tape = w.1 → cmd.PlacedOn active) := by
      intro tape hist j _ hLen hStart hEnd hAccept
      obtain ⟨cmd,hReport,hWord,hPlaced⟩ := hSpec tape hist j hLen (by rwa [← hPrep]) hEnd hAccept
      exact ⟨cmd,hReport,hWord,fun he => hPlaced (he.symm ▸ hw.2.2.1)⟩
    have hLen : w.2.length = P.steps.length := hw.1.trans hPrep.symm
    have hRound : V.rounds x = P.steps.length+rounds := by rwa [hPrep]
    simpa only [value,hPrep,next,accept] using
      sharedEvalVerifier_continuationEffect M P gates reports rounds active V lam C w.1 event w.2 hLen hRound hLocal hDecoder
  have sameValue (labels : List ((Fin 9 → Axis) × Qubits 9)) (reply : List Str)
      (w z : Str × Transcript) (hw : Ready labels reply w) (hz : Ready labels reply z) (ψ : QState P.n) :
      value w ψ = value z ψ := by
    have hBound : sourceBits ≤ boundary := hFront.sourceCoins_le_preparationOffset lam C referenceTape
    have hPlans : protocolRosterPlansFromTape lam C boundary w.1 = plans :=
      protocolRosterPlansFromTape_eq_of_drop lam C sourceBits boundary w.1 referenceTape hBound hw.2.2.1
    have hTape : w.1.drop sourceBits = z.1.drop sourceBits := hw.2.2.1.trans hz.2.2.1.symm
    let start := 2*N+1
    have hRaw (j : ℕ) (hj : start ≤ j) :
        (w.2.getD j ([],[])).2.take (V.msgBound x) = (z.2.getD j ([],[])).2.take (V.msgBound x) := by
      have he : (w.2.drop start).map (fun row => row.2.take (V.msgBound x)) =
          (z.2.drop start).map (fun row => row.2.take (V.msgBound x)) := hw.2.2.2.2.trans hz.2.2.2.2.symm
      have hGet := congrArg (fun ls : List Str => ls[j-start]?) he
      simp only [List.getElem?_map,List.getElem?_drop,show start+(j-start) = j by omega] at hGet
      have hD := congrArg (fun o : Option Str => o.getD []) hGet
      simp only [List.getD_eq_getElem?_getD]
      cases hwj : w.2[j]? <;> cases hzj : z.2[j]? <;>
        simp only [hwj,hzj,Option.getD_none,Option.getD_some,Option.map_none,Option.map_some,List.take_nil] at hD ⊢ <;> exact hD
    have hEffects := hCallbacks.effect_eq Q event lam C w.1 z.1 w.2 z.2
    have hExplicit : protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length w.1 = plans := hPlans
    simp only [hExplicit] at hEffects
    have hEqual : adaptiveEffect Q (next w) (accept w) cut (V.rounds x-cut) w.2 =
        adaptiveEffect Q (next z) (accept z) cut (V.rounds x-cut) z.2 :=
      hEffects hw.1 hz.1 hw.2.1 hz.2.1 hTape (hw.2.2.2.1.trans hz.2.2.2.1.symm) hRaw
    have hCount : V.rounds x-cut = rounds := by rw [hRounds,Nat.add_sub_cancel_left]
    rw [hCount] at hEqual
    let incoming : QState Q.n := appendZeroState ψ work
    exact (runFrom_eq_adaptiveEffect Q (next w) (accept w) cut rounds w.2 incoming).trans
      ((congrArg (fun E => (quad E incoming).re) hEqual).trans
        (runFrom_eq_adaptiveEffect Q (next z) (accept z) cut rounds z.2 incoming).symm)
  let law (labels : List ((Fin 9 → Axis) × Qubits 9)) (reply : List Str) : Matrix (Qubits n) (Qubits n) ℂ :=
    if h : ∃ w, Ready labels reply w then Classical.choose (existsEffect labels reply (Classical.choose h)
      (Classical.choose_spec h)) else 0
  refine ⟨fun axes labels tr => law (List.ofFn fun i => (axes i,labels i)) (raw tr),?_,?_⟩
  · intro axes labels tr
    let labels' := List.ofFn fun i => (axes i,labels i)
    change IndependentEnsembleHybrid.IsEffect (law labels' (raw tr))
    by_cases h : ∃ w, Ready labels' (raw tr) w
    · simp only [law,dif_pos h]
      exact (Classical.choose_spec (existsEffect _ _ (Classical.choose h) (Classical.choose_spec h))).1
    · simp only [law,dif_neg h]
      exact ⟨Matrix.PosSemidef.zero,by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
  · intro axes labels tr tape history hReal ψ next' accept'
    let labels' := List.ofFn fun i => (axes i,labels i)
    let reply := raw tr
    let w := (tape,history)
    have hReal' : Ready labels' reply w := hReal
    have hExists : ∃ z, Ready labels' reply z := ⟨w,hReal'⟩
    let z := Classical.choose hExists
    have hz : Ready labels' reply z := Classical.choose_spec hExists
    change value w ψ = (law labels' reply * referenceMarginal active (Matrix.vecMulVec ψ (star ψ))).trace.re
    simp only [law,dif_pos hExists]
    exact (sameValue labels' reply w z hReal' hz ψ).trans ((Classical.choose_spec (existsEffect labels' reply z hz)).2 ψ)

end QSampVerif.HNTest.NativeMeasurement


