-- Prove2me | Definitions.hex_0c.hex_37.Def_CVQC_CCZ_119f35a411
-- name    : CVQC_CCZ_119f35a411
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:41:20.227826+00:00
-- url     : https://prove2.me/theorems/0c3741ed-8c71-534d-b4f2-ca6e1daa32b8
-- title:
--   CCZ Native Original Node Use History
-- statement:
--   - **CCZ Native Original Node Use History.** In the complete original node raw path, the original use ciphertext operator and raw Fourier record are exactly those of the adaptive normalized-reference history.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeUseHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeUseHistory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeUseHistory.lean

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

import Definitions.hex_56.hex_cd.Def_CVQC_CCZ_14dd03333c
import Definitions.hex_18.hex_f5.Def_CVQC_CCZ_2a46ffe5a0
import Definitions.hex_4d.hex_4a.Def_CVQC_CCZ_ab4b698dc2



set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Use := 14*10
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := L.OriginalNodeLoadedReference node member

/-- In the complete original node raw path, the original use
ciphertext operator and raw Fourier record are exactly those of the
adaptive normalized-reference history. -/
theorem originalNodeCompressedCiphertextOperator_useHistory
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (P : Prover) (next : Transcript → Str) (start : ℕ) (prior : Transcript)
    (first : Path P start 1) (a : Path P (start+1) Use) (tail : Path P (start+141) 13)
    (hLen : start+154 ≤ P.steps.length)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) :
    let word := appendPath P start 1 (Use+13) first (appendPath P (start+1) Use 13 a tail)
    let F := NativePacketPathFields.adaptive P next start (1+(Use+13)) word prior
    let earlier := prior ++ (adaptiveRecords P next start 1 first prior).map Prod.snd
    let m := nativeUseLayerGroupWidth v
    let history := nativePacketProverPauliPathEquiv P m (start+1) Use (a,q)
    let step (k : ℕ) := nativePacketProverStep P (start+1+k)
    let fields := nativePacketHistoryReadPath m step next earlier history
      (fun k _ => nativeCCZOriginalLayerSelector v cap k) (fun _ => ∅)
    let useFields : NativePacketPathFields P.n := ⟨fields.step,fields.msg,fields.raw⟩
    let K := nativePreparedPacketDirectHistoryOperator (C := fun k => NativeUseLayerRegister v split tr k (L.Load node member))
      m step (fun k _ => nativeCCZOriginalLayerSelector v cap k) next earlier
      (fun k _ => nativeUseLayerPrepareAt v split tr k) (L.originalNodeEncoderOuter node member split tr F G) Use history
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap useFields i)
    (fun i : Fin 14 => (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i)) = records ∧
      L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d (L.originalNodeEncoderOuter node member split tr F G) =
      L.originalNodeCiphertextTail node member cap F s d (L.originalNodeUseTerminalOuter node member split tr records K) := by
  intro word F earlier m history step fields useFields K records
  let I := originalNodeFieldSuffix F 1
  let S (k width : ℕ) := @nativeCCZOriginalLayerSelector v cap k width
  let R := I.readPath (fun k => S k (I.step k).outW.length) (fun _ => ∅)
  have hI : I = NativePacketPathFields.adaptive P next (start+1) (Use+13)
      (appendPath P (start+1) Use 13 a tail) earlier :=
    NativePacketPathFields.adaptive_suffix_appendPath P next start 1 (Use+13) first
      (appendPath P (start+1) Use 13 a tail) prior
  have hRecs : R.records 0 Use = adaptiveRecords P next (start+1) Use a earlier := by
    change (I.readPath (fun k => S k (I.step k).outW.length) (fun _ => ∅)).records 0 Use = _
    revert hI
    generalize I = J
    intro h
    subst J
    exact NativePacketPathFields.adaptive_readPath_records_appendPath_left P next (start+1) Use 13 a tail earlier hLen _ _
  let W := nativeUseLayerPrepareAt (Ref := L.Load node member) v split tr
  let C (k : ℕ) := NativeUseLayerRegister v split tr k (L.Load node member)
  let G₀ := L.originalNodeEncoderOuter node member split tr F G
  have hUseLen : start+1+Use ≤ P.steps.length := by change start+1+140 ≤ P.steps.length; omega
  have hPre := nativeAdaptiveReadPath_fixedDirectOperator_eq
    (B := C)
    P m next (start+1) Use earlier a hUseLen q S R (fun _ => rfl) hRecs W G₀
  let e : physicalReadPathEnd 0 Use = Use := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
  have hCipher : R.fixedDirectPauliOperator (C := C) W 0 Use q G₀ =
      K.submatrix id (Equiv.cast (congrArg C e)) := hPre
  have hHistory : fields.records 0 Use = R.records 0 Use :=
    (nativePacketHistoryReadPath_adaptive_records P m (start+1) Use next earlier a q hUseLen
      (fun k _ => nativeCCZOriginalLayerSelector v cap k) (fun _ => ∅)).trans hRecs.symm
  have hRaw (j : Fin Use) : List.ofFn (I.raw j) = List.ofFn (useFields.raw j) := by
    rw [NativePacketReadPath.records_ofFn,NativePacketReadPath.records_ofFn] at hHistory
    have h := congrArg (Prod.snd ∘ Prod.snd) (congrFun (List.ofFn_injective hHistory) j)
    have he : List.ofFn (I.raw (0+j.val)) = List.ofFn (useFields.raw (0+j.val)) := h.symm
    rwa [Nat.zero_add] at he
  have hRawTable : nativeCCZOriginalLayerRaw v cap I = nativeCCZOriginalLayerRaw v cap useFields := by
    unfold nativeCCZOriginalLayerRaw
    apply congrArg (nativeUseLayerRawTableEquiv v).symm
    funext j
    let g := nativeUseLayerGroup (nativeUseLayerAddress j).2
    have hl : nativeCCZOriginalLayerSelector v cap j (I.raw j) =
        (nativeUseLayerWordEquiv v j).symm (targetCCZGroupNativeSelector v g cap (I.raw j)) := dif_pos j.isLt
    have hr : nativeCCZOriginalLayerSelector v cap j (useFields.raw j) =
        (nativeUseLayerWordEquiv v j).symm (targetCCZGroupNativeSelector v g cap (useFields.raw j)) := dif_pos j.isLt
    rw [hl,hr]
    apply congrArg (nativeUseLayerWordEquiv v j).symm
    unfold targetCCZGroupNativeSelector
    rw [hRaw j]
  refine ⟨congrArg (fun f i => (useBankRawRecordEquiv v).symm (f i)) hRawTable,?_⟩
  change L.originalNodeCiphertextTail node member cap F s d
    (L.originalNodeUseTerminalOuter node member split tr
      (fun i => (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap I i))
      (R.fixedDirectPauliOperator (C := C) W 0 Use q G₀)) = _
  rw [hCipher,hRawTable]
  have he : Equiv.cast (congrArg C e) = Equiv.refl (C Use) := by
    apply Equiv.ext
    intro a
    rfl
  rw [he]
  rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


