-- Prove2me | Definitions.hex_4d.hex_4a.Def_CVQC_CCZ_ab4b698dc2
-- name    : CVQC_CCZ_ab4b698dc2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:43:03.744076+00:00
-- url     : https://prove2.me/theorems/4d4ab8c2-6895-599f-b70b-12b758fe8bc6
-- title:
--   CCZ Native Original Node Compressed Operator
-- statement:
--   - **CCZ Native Original Node Compressed Operator.** The full original common ciphertext operator starting on exactly the loaded original physical bank after the outer encoder. The removed packet coordinates are filled only in the intermediate ambient syndrome chart, using the actual authenticated raw table.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeCompressedOperator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeCompressedOperator.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeCompressedOperator.lean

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

import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496



set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev UseTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := P.OriginalNodeLoadedReference node member

/-- The full original common ciphertext operator starting on exactly
the loaded original physical bank after the outer encoder. The
removed packet coordinates are filled only in the intermediate
ambient syndrome chart, using the actual authenticated raw table. -/
noncomputable def originalNodeCompressedCiphertextOperator {n : ℕ}
    [Fintype (P.Ref node member)] [DecidableEq (P.Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (q : UseTape v) (s : Word v × Word v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Ref node member)) ℂ) :
    Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ :=
  let I := originalNodeFieldSuffix F 1
  let L := I.readPath (fun k => nativeCCZOriginalLayerSelector v cap k) (fun _ => ∅)
  let C (k : ℕ) := NativeUseLayerRegister v split tr k (P.Ref node member)
  let W := nativeUseLayerPrepareAt (Ref := P.Ref node member) v split tr
  let G₁ := L.fixedDirectPauliOperator (C := C) W 0 Cuts q G
  let raws (i : Fin 14) := (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap I i)
  let A := P.originalNodeUseTerminalOuter node member split tr raws G₁
  P.originalNodeCiphertextTail node member cap F s d A

attribute [local irreducible] NativePacketReadPath.fixedDirectPauliOperator nativeUseLayerPrepareAt
  originalDecoderDirectOuter nativeOriginalSyndromePrepare originalNodeUseTerminalOuter

/-- The physically compressed native node keeps the same fixed
ciphertext operator across all compatible strict original decoded
path refinements. -/
theorem originalNodeCompressedCiphertextOperator_of_guards {n : ℕ}
    [Fintype (P.Ref node member)] [DecidableEq (P.Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (cap : ℕ) (F : NativePacketPathFields n) (q : UseTape v) (s : Word v × Word v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Ref node member)) ℂ) :
    let I := originalNodeFieldSuffix F 1
    let L := nativeCCZOriginalLayerReadPath cap I π split tr b
    let C (k : ℕ) := NativeUseLayerRegister v split tr k (P.Ref node member)
    let W := nativeUseLayerPrepareAt (Ref := P.Ref node member) v split tr
    let G₁ := L.fixedDirectPauliOperator (C := C) W 0 Cuts q G
    let raws (i : Fin 14) := (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap I i)
    let A := P.originalNodeUseTerminalOuter node member split tr raws G₁
    let K := A * (nativeOriginalSyndromePrepare (P.syndromePlace node member))ᴴ
    let G₂ := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap)
      (F.msg 141) K (F.raw 141) s
    let G₃ := answerOperator (F.step 142) (F.msg 142) (F.raw 142) * G₂ *
      (P.originalDecoderFullSyndromePrepare node member)ᴴ
    originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π bell d G₃ =
      P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d G := by
  intro I L C W G₁ raws A K G₂ G₃
  let read := fun k => @nativeCCZOriginalLayerSelector v cap k (I.step k).outW.length
  let P₁ := I.readPath read (fun _ => ∅)
  have hUse : G₁ = P₁.fixedDirectPauliOperator (C := C) W 0 Cuts q G := by
    change (nativeCCZOriginalLayerReadPath cap I π split tr b).fixedDirectPauliOperator (C := C) W 0 Cuts q G = _
    unfold nativeCCZOriginalLayerReadPath
    exact fixedDirectReadPath_guard_irrel (C := C) (m := nativeUseLayerGroupWidth v) I read _ _ W 0 Cuts q G
  calc
    _ = originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) (Equiv.refl _) (fun _ => (false,false)) d G₃ :=
      originalDecoderDirectOuter_independent _ _ _ _ _ _ _ _
    _ = _ := by
      let tail (J : Matrix (Qubits n) (C (physicalReadPathEnd 0 Cuts)) ℂ) :=
        P.originalNodeCiphertextTail node member cap F s d
          (P.originalNodeUseTerminalOuter node member split tr raws J)
      change tail G₁ = tail (P₁.fixedDirectPauliOperator (C := C) W 0 Cuts q G)
      exact congrArg tail hUse

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ


