-- Prove2me | Definitions.hex_ea.hex_a1.Def_CVQC_CCZ_1c6ce82855
-- name    : CVQC_CCZ_1c6ce82855
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:40:05.96158+00:00
-- url     : https://prove2.me/theorems/eaa17561-12dd-5279-aa98-1748314a88df
-- title:
--   CCZ Native Original Adaptive Retirement Reference
-- statement:
--   - **CCZ Native Original Adaptive Retirement Reference.** After summing the actual original syndrome and decoder reply histories, the inactive ciphertext basis labels can be retired in the same reference calculation. The output is on the original live three-packet chart and arbitrary outside reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveRetirementReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveRetirementReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveRetirementReference.lean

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

import Definitions.hex_54.hex_28.Def_CVQC_CCZ_0aa490f60f



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := L.OriginalDecoderRetainedBasis node member
private abbrev Ext := L.OriginalDecoderExternalReference node member
private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (L.syndromePlace node member)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

attribute [local irreducible] nativeOriginalSyndromePrepare originalDecoderFullSyndromePrepare
  originalDecoderJointReference nativePreparedPacketDirectHistoryOperator refMass extendMeasuredReference

set_option linter.style.haveILetI false in
/-- After summing the actual original syndrome and decoder reply
histories, the inactive ciphertext basis labels can be retired in
the same reference calculation. The output is on the original live
three-packet chart and arbitrary outside reference. -/
theorem originalNodeAdaptiveTailInactive_reference {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (RegisterBasis v 3 × L.Ext node member) (RegisterBasis v 3 × L.Ext node member) ℂ) :
    let s := step 141
    let i := step 142
    let bell (j : ℕ) := step (143+j)
    let m : ℕ → ℕ := fun _ => BellWidth v
    letI := nativePacketPauliHistoryFintype m bell 11
    let S : Matrix (Syn v × L.Input node member) (Qubits ambient) ℂ := nativeOriginalSyndromePrepare (L.syndromePlace node member)
    let W : Matrix (OriginalDecoderBasis v (L.Ref node member) 0) (L.Input node member) ℂ :=
      L.originalDecoderFullSyndromePrepare node member
    let E := originalDecoderFinalBasis v (L.Ref node member)
    let D := originalDecoderActiveBasis v (L.Ext node member)
    let Λ := (liveReference (Inactive v) Ω).submatrix D D
    let J : Matrix (L.Input node member) (OriginalDecoderBasis v (L.Ref node member) 0) ℂ :=
      W.conjTranspose * originalDecoderJointReference Λ 0
    let Γ : Matrix (L.Input node member) (L.Input node member) ℂ := J * W
    let H : Matrix (Qubits ambient) (Syn v × L.Input node member) ℂ :=
      S.conjTranspose * extendMeasuredReference (36*(3*7^v)) Γ
    let T : Matrix (Qubits ambient) (Qubits ambient) ℂ := H * S
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (bell j).outW.length => originalDecoderBellSelector v cap raw
    let prep (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v (L.Ref node member) (Equiv.refl _) j
    let syn (raw : Qubits s.outW.length) := initial ++ [(next initial,List.ofFn raw)]
    let inv (raw : Qubits s.outW.length) (r : Qubits i.outW.length) := syn raw ++ [(next (syn raw),List.ofFn r)]
    let K (raw : Qubits s.outW.length) (q : Syn v × Syn v) :=
      nativePacketResponsePauli s (nativeOriginalSyndromeSelector v cap) (next initial) (G*Sᴴ) raw q
    let A (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length) :=
      answerOperator i (next (syn raw)) r * K raw q * Wᴴ
    let endOp (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length)
        (hist : NativePacketPauliHistory m bell 11) :=
      nativePreparedPacketDirectHistoryOperator m bell select next (inv raw r) prep (A raw q r) 11 hist
    (∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, ∑ r : Qubits i.outW.length,
      ∑ hist : NativePacketPauliHistory m bell 11, ∑ a : Inactive v,
        refMass Ω (discardedResourceResidual (((endOp raw q r hist).submatrix id E.symm).submatrix id D.symm) a)) =
      refMass T G := by
  intro s i bell m S W E D Λ J Γ H T select prep syn inv K A endOp
  letI := nativePacketPauliHistoryFintype m bell 11
  have hLocal (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length)
      (hist : NativePacketPauliHistory m bell 11) :
      (∑ a : Inactive v, refMass Ω (discardedResourceResidual (((endOp raw q r hist).submatrix id E.symm).submatrix id D.symm) a)) =
        refMass (originalDecoderJointReference Λ 11) (endOp raw q r hist) := by
    have h := originalDecoderTerminalInactive_reference_on
      (inferInstance : Fintype (OriginalDecoderBasis v (L.Ref node member) 11)) Ω (endOp raw q r hist)
    dsimp only at h
    exact h
  calc
    _ = ∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, ∑ r : Qubits i.outW.length,
        ∑ hist : NativePacketPauliHistory m bell 11, refMass (originalDecoderJointReference Λ 11) (endOp raw q r hist) :=
      Finset.sum_congr rfl (fun raw _ => Finset.sum_congr rfl (fun q _ =>
        Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun hist _ => hLocal raw q r hist))))
    _ = _ := by
      have h := L.originalNodeAdaptiveTail_reference node member cap step next initial G Λ
      dsimp only at h
      exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


