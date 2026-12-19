-- Prove2me | Definitions.hex_fd.hex_35.Def_CVQC_CCZ_b97fca794e
-- name    : CVQC_CCZ_b97fca794e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:12:02.301654+00:00
-- url     : https://prove2.me/theorems/fd35fa29-ae91-5bcc-9307-200ec85561ac
-- title:
--   CCZ Native Original Use Joint Reference
-- statement:
--   - **CCZ Native Original Use Joint Reference.** Every original use preparation pulls back the measured uniform reference while carrying the same arbitrary joint outside matrix.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalUseJointReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseJointReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseJointReference.lean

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

import Definitions.hex_49.hex_4d.Def_CVQC_CCZ_5854285036



set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation NativeFixedTranscript
open scoped Matrix Classical

private abbrev Cuts := 14*10
private abbrev Word (v k : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v k)

/-- Every original use preparation pulls back the measured uniform
reference while carrying the same arbitrary joint outside matrix. -/
theorem nativeUseLayerPrepareAt_jointReference {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix Ref Ref ℂ) (k : ℕ) (hk : k < Cuts) :
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tracks k
    nativePreparedPacketReference P (liveReference (NativeUseLayerLive v split tracks (k+1)) Ω) =
      liveReference (NativeUseLayerLive v split tracks k) Ω := by
  intro P
  let Q := nativeUseLayerCorePrepare v split tracks k
  let A := NativeUseLayerLive v split tracks k
  let B := NativeUseLayerLive v split tracks (k+1)
  let M := Word v k
  obtain ⟨hQ,hQ'⟩ := nativeUseLayerCorePrepare_unitary v split tracks k hk
  let d : DecidableEq (M × B) := @instDecidableEqProd M B inferInstance inferInstance
  have hRight : Q * Qᴴ = (@Matrix.one (M × B) ℂ d Complex.instZero Complex.instOne).one := by
    rw [hQ']
    exact congrArg (fun dd => (@Matrix.one (M × B) ℂ dd Complex.instZero Complex.instOne).one) (Subsingleton.elim _ _)
  have hp : Pᴴ * P = 1 := (nativeUseLayerPrepareAt_unitary v split tracks k hk).1
  have hT : P * liveReference A Ω * Pᴴ = extendMeasuredReference (nativeUseLayerGroupWidth v k) (liveReference B Ω) := by
    change nativeUseLayerPrepareAt v split tracks k * liveReference A Ω *
      (nativeUseLayerPrepareAt (Ref := Ref) v split tracks k)ᴴ = _
    rw [nativeUseLayerPrepareAt_transport]
    exact (loadedRound_reference_transport (m := nativeUseLayerGroupWidth v k) (L₀ := A) (L := B)
      (S := Ref) Q ⟨hQ,hRight⟩ Ω).2
  change Pᴴ * extendMeasuredReference (nativeUseLayerGroupWidth v k) (liveReference B Ω) * P = liveReference A Ω
  rw [← hT]
  calc
    _ = (Pᴴ * P) * liveReference A Ω * (Pᴴ * P) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp,Matrix.one_mul,Matrix.mul_one]

/-- Summing every complete raw response and measured Pauli in the
actual fourteen-use chronology preserves the arbitrary joint reference. -/
theorem nativeCCZOriginalLayer_adaptiveJointReference {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix Ref Ref ℂ) (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tracks 0 Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    letI := nativePacketPauliHistoryFintype m step Cuts
    let C (k : ℕ) := NativeUseLayerRegister v split tracks k Ref
    let K := nativePreparedPacketDirectHistoryOperator (C := C) m step
      (fun k _ => nativeCCZOriginalLayerSelector v cap k) next initial (fun k _ => nativeUseLayerPrepareAt v split tracks k) G
    (∑ h : NativePacketPauliHistory m step Cuts, refMass (liveReference (NativeUseLayerLive v split tracks Cuts) Ω) (K Cuts h)) =
      refMass (liveReference (NativeUseLayerLive v split tracks 0) Ω) G := by
  intro m C K
  refine nativePreparedPacketDirectHistory_reference_on (C := C)
    m step (fun k _ => nativeCCZOriginalLayerSelector v cap k) next initial (fun k _ => nativeUseLayerPrepareAt v split tracks k)
    G (fun k => liveReference (NativeUseLayerLive v split tracks k) Ω) Cuts ?_
  intro k hk _
  exact (nativeUseLayerPrepareAt_jointReference split tracks Ω k hk).symm

end QSampVerif.CCZInjection


