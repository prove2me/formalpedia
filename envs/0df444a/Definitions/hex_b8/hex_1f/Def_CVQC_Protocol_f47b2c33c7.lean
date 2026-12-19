-- Prove2me | Definitions.hex_b8.hex_1f.Def_CVQC_Protocol_f47b2c33c7
-- name    : CVQC_Protocol_f47b2c33c7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:30:29.211175+00:00
-- url     : https://prove2.me/theorems/b81f3dcb-49f9-5da7-986d-8dbf2a932fbc
-- title:
--   Prepared Finish Compact
-- statement:
--   - **Prepared Finish Compact.** The finish effect from the original verifier history can be used on compact copy states. The same effect evaluates the original physical history and a compact state placed at the original addresses.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolPreparedFinishCompact](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedFinishCompact.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedFinishCompact.lean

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

import Definitions.hex_2c.hex_b8.Def_CVQC_Protocol_c1decd2f3c
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c



set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram
open scoped Classical Matrix

noncomputable section

/-- The finish effect from the original verifier history can be used on
compact copy states. The same effect evaluates the original physical
history and a compact state placed at the original addresses. -/
theorem ProtocolPreparedFinishWitness.compact {S : QFHEScheme} {p : RSPPublicSetup}
    {front V : ClassicalVerifier} {x later : Str} {Q : Prover} {cut rounds core n r m : ℕ}
    {active : Fin n ↪ Fin core} {embedInput : QState core → QState Q.n}
    {event : Finset Str} {raw : Transcript → List Str}
    (hFinish : ProtocolPreparedFinishWitness S p front V x later Q cut rounds (r := r) active embedInput event raw)
    (e : Fin m ↪ Fin core) (data : Fin n ↪ Fin m) (hPlace : data.trans e = active) :
    ∃ finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript →
        Matrix (Qubits m) (Qubits m) ℂ,
      (∀ axes labels tr, IndependentEnsembleHybrid.IsEffect (finish axes labels tr)) ∧
      ∀ axes labels tr (tape : Str) (history : Transcript),
        ProtocolPreparedFinishHistory S p front V x later (List.ofFn fun i => (axes i,labels i)) (raw tr) (tape,history) →
        let next (hist : Transcript) := (V.next (V.view x tape hist)).take (V.msgBound x)
        let accept (hist : Transcript) := acceptedEvent (V.output (V.view x tape hist)) event
        (∀ ψ : QState core,
          runFrom (party next accept) Q (some [true]) cut rounds history (embedInput ψ) =
            (finish axes labels tr * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re) ∧
        ∀ φ : QState m,
          runFrom (party next accept) Q (some [true]) cut rounds history (embedInput (placeZeroSpectators e φ)) =
            (finish axes labels tr * Matrix.vecMulVec φ (star φ)).trace.re := by
  obtain ⟨finish,hBound,hLaw⟩ := hFinish
  refine ⟨fun axes labels tr => liftReferenceEffect data (finish axes labels tr),
    fun axes labels tr => liftReferenceEffect_bounded data _ (hBound axes labels tr),?_⟩
  intro axes labels tr tape history hHistory next accept
  have hTrace (ψ : QState core) :
      (liftReferenceEffect data (finish axes labels tr) * referenceMarginal e
        (Matrix.vecMulVec ψ (star ψ))).trace.re =
      (finish axes labels tr * referenceMarginal active (Matrix.vecMulVec ψ (star ψ))).trace.re := by
    rw [← quad_liftReferenceEffect e, liftReferenceEffect_trans,hPlace,quad_liftReferenceEffect]
  have hRun (ψ : QState core) :
      runFrom (party next accept) Q (some [true]) cut rounds history (embedInput ψ) =
        (liftReferenceEffect data (finish axes labels tr) * referenceMarginal e
          (Matrix.vecMulVec ψ (star ψ))).trace.re :=
    (hLaw axes labels tr tape history hHistory ψ).trans (hTrace ψ).symm
  refine ⟨hRun,fun φ => ?_⟩
  have h := hRun (placeZeroSpectators e φ)
  rw [referenceMarginal_placeZeroSpectators] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement


