-- Prove2me | Definitions.hex_1d.hex_9d.Def_CVQC_CCZ_14c3ac4fc3
-- name    : CVQC_CCZ_14c3ac4fc3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:55:48.091927+00:00
-- url     : https://prove2.me/theorems/1d9da8d7-f69e-50ff-bd4b-4e27ca717670
-- title:
--   CCZ Native Original Adaptive Encoder Reference
-- statement:
--   - **CCZ Native Original Adaptive Encoder Reference.** The first original native response conserves joint reference mass on the true loaded use carrier, pulled back through the original fixed public encoder.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveEncoderReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveEncoderReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveEncoderReference.lean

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

import Definitions.hex_19.hex_ad.Def_CVQC_CCZ_017667deef
import Definitions.hex_fd.hex_35.Def_CVQC_CCZ_b97fca794e
import Definitions.hex_23.hex_28.Def_CVQC_GraphState_0ae491a5fc



set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := L.OriginalNodeLoadedReference node member
private abbrev Cuts := 14*10

/-- The first original native response conserves joint reference
mass on the true loaded use carrier, pulled back through the
original fixed public encoder. -/
theorem originalNodeEncoderOuter_reference {n : ℕ} [Fintype (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : RoundStep n) (msg : Str) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (NativeUseLayerRegister v split tr 0 (L.Load node member))
      (NativeUseLayerRegister v split tr 0 (L.Load node member)) ℂ) :
    let fields (raw : Qubits s.outW.length) : NativePacketPathFields n := ⟨fun _ => s,fun _ => msg,fun _ => raw⟩
    let W := L.originalNodeEncoderMatrix node
    let E := L.originalNodeLoadedInputBasis node member split tr
    (∑ raw : Qubits s.outW.length, refMass Ω (L.originalNodeEncoderOuter node member split tr (fields raw) G)) =
      refMass (Wᴴ * (Ω.submatrix E E) * W) G := by
  intro fields W E
  let K := G * Wᴴ
  have hPoint (raw : Qubits s.outW.length) :
      L.originalNodeEncoderOuter node member split tr (fields raw) G =
        answerOperator s msg raw * K.submatrix id E.symm := by
    change (answerOperator s msg raw * G * Wᴴ).submatrix id E.symm = _
    rw [Matrix.mul_assoc]
    ext a b
    rw [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hResponse := nativeMBQCUnmeasuredRaw_reference s msg K 1 Ω E.symm
    (by rw [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one])
  have h₁ : (∑ raw : Qubits s.outW.length, refMass Ω (answerOperator s msg raw * K.submatrix id E.symm)) =
      refMass (Ω.submatrix E E) K := by
    simpa only [Matrix.mul_one,Equiv.symm_symm] using hResponse
  calc
    _ = ∑ raw : Qubits s.outW.length, refMass Ω (answerOperator s msg raw * K.submatrix id E.symm) :=
      Finset.sum_congr rfl (fun raw _ => congrArg (refMass Ω) (hPoint raw))
    _ = _ := h₁.trans (by
      unfold refMass K
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc])

set_option linter.style.haveILetI false in
/-- The original encoder and all 140 subsequent use replies are
summed inside one adaptive transcript. The joint reference is carried
from the original use terminal back to the actual encoder input. -/
theorem originalNodeAdaptiveEncoderUse_reference {n : ℕ}
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (Ω : Matrix (L.Load node member) (L.Load node member) ℂ) (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let s := step 0
    let use (k : ℕ) := step (1+k)
    letI := nativePacketPauliHistoryFintype m use Cuts
    let C (k : ℕ) := NativeUseLayerRegister v split tr k (L.Load node member)
    let fields (raw : Qubits s.outW.length) : NativePacketPathFields n :=
      ⟨fun _ => s,fun _ => next initial,fun _ => raw⟩
    let W := L.originalNodeEncoderMatrix node
    let E := L.originalNodeLoadedInputBasis node member split tr
    let ref (k : ℕ) := liveReference (NativeUseLayerLive v split tr k) Ω
    let A (raw : Qubits s.outW.length) := L.originalNodeEncoderOuter node member split tr (fields raw) G
    let K (raw : Qubits s.outW.length) :=
      nativePreparedPacketDirectHistoryOperator (C := C) m use
        (fun k _ => nativeCCZOriginalLayerSelector v cap k) next (initial ++ [(next initial,List.ofFn raw)])
        (fun k _ => nativeUseLayerPrepareAt v split tr k) (A raw)
    (∑ raw : Qubits s.outW.length, ∑ h : NativePacketPauliHistory m use Cuts, refMass (ref Cuts) (K raw Cuts h)) =
      refMass (Wᴴ * ((ref 0).submatrix E E) * W) G := by
  intro m s use C fields W E ref A K
  letI := nativePacketPauliHistoryFintype m use Cuts
  have hUse (raw : Qubits s.outW.length) :
      (∑ h : NativePacketPauliHistory m use Cuts, refMass (ref Cuts) (K raw Cuts h)) = refMass (ref 0) (A raw) := by
    have h := nativeCCZOriginalLayer_adaptiveJointReference split tr Ω cap use next
      (initial ++ [(next initial,List.ofFn raw)]) (A raw)
    dsimp only at h
    exact h
  calc
    _ = ∑ raw : Qubits s.outW.length, refMass (ref 0) (A raw) := Finset.sum_congr rfl (fun raw _ => hUse raw)
    _ = _ := L.originalNodeEncoderOuter_reference node member split tr s (next initial) G (ref 0)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


