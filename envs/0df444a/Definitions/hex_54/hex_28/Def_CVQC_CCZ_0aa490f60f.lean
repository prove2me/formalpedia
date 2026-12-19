-- Prove2me | Definitions.hex_54.hex_28.Def_CVQC_CCZ_0aa490f60f
-- name    : CVQC_CCZ_0aa490f60f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:34:20.108165+00:00
-- url     : https://prove2.me/theorems/5428c791-286b-5f75-83f4-ab953b72f125
-- title:
--   CCZ Native Original Adaptive Tail Reference
-- statement:
--   - **CCZ Native Original Adaptive Tail Reference.** The original post-use node, with the actual adaptive messages and all full syndrome, inverse-CNOT and Bell replies, conserves the joint ciphertext reference across all three local stages in chronology.
--   - **CCZ Native Original Decoder Retirement Reference.** The original eleven-Bell joint reference is preserved by dropping the fully consumed Bell chart and summing the exact inactive decoder labels. The remaining reference is on the original three live packets and the same external register.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveTailReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveTailReference.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderRetirementReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderRetirementReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveTailReference.lean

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

import Definitions.hex_fe.hex_71.Def_CVQC_CCZ_ac59585a1c
import Definitions.hex_42.hex_97.Def_CVQC_CCZ_f2ce0f32ad
import Definitions.hex_b9.hex_fe.Def_CVQC_CCZ_7f5201bdb0
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveTailReference


set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePrepare originalDecoderFullSyndromePrepare
  originalDecoderJointReference nativePreparedPacketDirectHistoryOperator refMass extendMeasuredReference

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Ref := L.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate1_Input := RegisterBasis v 42 × AmbientPacketReference (L.syndromePlace node member)
private abbrev cvqcPrivate1_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)

set_option linter.style.haveILetI false in
/-- The original post-use node, with the actual adaptive messages and
all full syndrome, inverse-CNOT and Bell replies, conserves the joint
ciphertext reference across all three local stages in chronology. -/
theorem originalNodeAdaptiveTail_reference {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (L.cvqcPrivate1_Ref node member) (L.cvqcPrivate1_Ref node member) ℂ) :
    let s := step 141
    let i := step 142
    let bell (j : ℕ) := step (143+j)
    let m : ℕ → ℕ := fun _ => cvqcPrivate1_BellWidth v
    letI := nativePacketPauliHistoryFintype m bell 11
    let S : Matrix (cvqcPrivate1_Syn v × L.cvqcPrivate1_Input node member) (Qubits ambient) ℂ := nativeOriginalSyndromePrepare (L.syndromePlace node member)
    let W : Matrix (OriginalDecoderBasis v (L.cvqcPrivate1_Ref node member) 0) (L.cvqcPrivate1_Input node member) ℂ :=
      L.originalDecoderFullSyndromePrepare node member
    let J : Matrix (L.cvqcPrivate1_Input node member) (OriginalDecoderBasis v (L.cvqcPrivate1_Ref node member) 0) ℂ :=
      W.conjTranspose * originalDecoderJointReference Ω 0
    let Γ : Matrix (L.cvqcPrivate1_Input node member) (L.cvqcPrivate1_Input node member) ℂ := J * W
    let H : Matrix (Qubits ambient) (cvqcPrivate1_Syn v × L.cvqcPrivate1_Input node member) ℂ :=
      S.conjTranspose * extendMeasuredReference (36*(3*7^v)) Γ
    let T : Matrix (Qubits ambient) (Qubits ambient) ℂ := H * S
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (bell j).outW.length => originalDecoderBellSelector v cap raw
    let prep (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v (L.cvqcPrivate1_Ref node member) (Equiv.refl _) j
    let syn (raw : Qubits s.outW.length) := initial ++ [(next initial,List.ofFn raw)]
    let inv (raw : Qubits s.outW.length) (r : Qubits i.outW.length) := syn raw ++ [(next (syn raw),List.ofFn r)]
    let K (raw : Qubits s.outW.length) (q : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v) :=
      nativePacketResponsePauli s (nativeOriginalSyndromeSelector v cap) (next initial) (G*Sᴴ) raw q
    let A (raw : Qubits s.outW.length) (q : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v) (r : Qubits i.outW.length) :=
      answerOperator i (next (syn raw)) r * K raw q * Wᴴ
    (∑ raw : Qubits s.outW.length, ∑ q : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v, ∑ r : Qubits i.outW.length,
      ∑ hist : NativePacketPauliHistory m bell 11,
        refMass (originalDecoderJointReference Ω 11)
          (nativePreparedPacketDirectHistoryOperator m bell select next (inv raw r) prep (A raw q r) 11 hist)) =
      refMass T G := by
  intro s i bell m S W J Γ H T select prep syn inv K A
  letI := nativePacketPauliHistoryFintype m bell 11
  have hBell (raw : Qubits s.outW.length) (q : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v) (r : Qubits i.outW.length) :
      (∑ hist : NativePacketPauliHistory m bell 11,
        refMass (originalDecoderJointReference Ω 11)
          (nativePreparedPacketDirectHistoryOperator m bell select next (inv raw r) prep (A raw q r) 11 hist)) =
        refMass (originalDecoderJointReference Ω 0) (A raw q r) := by
    have h := originalDecoderDirectHistory_joint_reference (Ref := L.cvqcPrivate1_Ref node member) Ω cap bell next (inv raw r) (A raw q r)
    dsimp only at h
    exact h
  have hInv (raw : Qubits s.outW.length) (q : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v) :
      (∑ r : Qubits i.outW.length, refMass (originalDecoderJointReference Ω 0) (A raw q r)) = refMass Γ (K raw q) :=
    originalInverseDecoderResponse_reference L node member i (next (syn raw)) (K raw q) (originalDecoderJointReference Ω 0)
  have hSyn : (∑ raw : Qubits s.outW.length, ∑ q : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v, refMass Γ (K raw q)) = refMass T G :=
    originalSyndromeResponse_reference (L.syndromePlace node member) cap s (next initial) G Γ
  calc
    _ = ∑ raw : Qubits s.outW.length, ∑ q : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v, ∑ r : Qubits i.outW.length,
        refMass (originalDecoderJointReference Ω 0) (A raw q r) :=
      Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => hBell raw q r
    _ = ∑ raw : Qubits s.outW.length, ∑ q : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v, refMass Γ (K raw q) :=
      Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun q _ => hInv raw q
    _ = _ := hSyn

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetirementReference


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate2_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The original eleven-Bell joint reference is preserved by dropping
the fully consumed Bell chart and summing the exact inactive decoder
labels. The remaining reference is on the original three live packets
and the same external register. -/
theorem originalDecoderTerminalInactive_reference {v : ℕ} {R O : Type*} [Fintype R] [DecidableEq R] [Fintype O]
    (Ω : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ)
    (G : Matrix O (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 11) ℂ) :
    let E := originalDecoderFinalBasis v (OriginalDecoderPadReference v R)
    let D := originalDecoderActiveBasis v R
    let H := (G.submatrix id E.symm).submatrix id D.symm
    let Λ := (liveReference (cvqcPrivate2_Inactive v) Ω).submatrix D D
    (∑ a : cvqcPrivate2_Inactive v, refMass Ω (discardedResourceResidual H a)) =
      refMass (originalDecoderJointReference Λ 11) G := by
  intro E D H Λ
  let W := G.submatrix id E.symm
  have hRetire : (∑ a : cvqcPrivate2_Inactive v, refMass Ω (discardedResourceResidual H a)) = refMass Λ W := by
    have h := originalDecoderInactiveOuter_reference (v := v) W Ω
    dsimp only at h
    exact h
  calc
    _ = refMass Λ W := hRetire
    _ = refMass (Λ.submatrix E E) G := refMass_reindex_columns G Λ E.symm
    _ = _ := congrArg (fun X => refMass X G) (originalDecoderJointReference_terminal Λ).symm

/-- The retirement reference also applies to the enumeration transported
by the actual original physical decoder placement. -/
theorem originalDecoderTerminalInactive_reference_on {v : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (I : Fintype (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 11))
    (Ω : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ)
    (G : Matrix O (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 11) ℂ) :
    let B := OriginalDecoderBasis v (OriginalDecoderPadReference v R) 11
    let E := originalDecoderFinalBasis v (OriginalDecoderPadReference v R)
    let D := originalDecoderActiveBasis v R
    let H := (G.submatrix id E.symm).submatrix id D.symm
    let Λ := (liveReference (cvqcPrivate2_Inactive v) Ω).submatrix D D
    (∑ a : cvqcPrivate2_Inactive v, refMass Ω (discardedResourceResidual H a)) =
      @refMass B O I _ (originalDecoderJointReference Λ 11) G := by
  intro B E D H Λ
  have h := originalDecoderTerminalInactive_reference Ω G
  dsimp only at h
  exact h.trans (congrArg (fun J : Fintype B => @refMass B O J _ (originalDecoderJointReference Λ 11) G)
    (Subsingleton.elim _ I))

end QSampVerif.TriorthogonalCCZ

end


