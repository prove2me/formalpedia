-- Prove2me | Definitions.hex_c6.hex_90.Def_CVQC_CCZ_5e0678615e
-- name    : CVQC_CCZ_5e0678615e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:41:45.024097+00:00
-- url     : https://prove2.me/theorems/c690e551-7f1e-5428-ab39-31ffe142816b
-- title:
--   CCZ Native Original Tail Record Congruence
-- statement:
--   - **CCZ Native Original Tail Record Congruence.** The native encoder outer operator uses exactly the first original row.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalTailRecordCongruence](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTailRecordCongruence.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTailRecordCongruence.lean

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
import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_29.hex_b6.Def_CVQC_TargetCircuit_bec30cd157



set_option autoImplicit false
set_option maxHeartbeats 1340000
set_option maxRecDepth 10400
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem responsePauli_row {n m : ℕ} {B : Type*} (select : ∀ w, Qubits w → NativeMeasuredWord m)
    (a b : RoundStep n) (x y : Str) (r : Qubits a.outW.length) (s : Qubits b.outW.length)
    (op : Matrix (Qubits n) (NativeMeasuredWord m × B) ℂ) (p : NativeMeasuredWord m × NativeMeasuredWord m)
    (h : (some a,x,List.ofFn r) = (some b,y,List.ofFn s)) :
    nativePacketResponsePauli a (select _) x op r p = nativePacketResponsePauli b (select _) y op s p := by
  have ha := Option.some.inj (congrArg Prod.fst h)
  subst b
  have hx := congrArg (Prod.fst ∘ Prod.snd) h
  have hs := List.ofFn_injective (congrArg (Prod.snd ∘ Prod.snd) h)
  exact congrArg₂ (fun msg raw => nativePacketResponsePauli a (select _) msg op raw p) hx hs

private theorem answer_row {n : ℕ} (a b : RoundStep n) (x y : Str)
    (r : Qubits a.outW.length) (s : Qubits b.outW.length)
    (h : (some a,x,List.ofFn r) = (some b,y,List.ofFn s)) :
    answerOperator a x r = answerOperator b y s := by
  have ha := Option.some.inj (congrArg Prod.fst h)
  subst b
  have hx := congrArg (Prod.fst ∘ Prod.snd) h
  have hs := List.ofFn_injective (congrArg (Prod.snd ∘ Prod.snd) h)
  exact congrArg₂ (answerOperator a) hx hs

/-- The native encoder outer operator uses exactly the first original row. -/
theorem originalNodeEncoderOuter_eq_of_row {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (F F' : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (row : F.record 0 = F'.record 0) :
    P.originalNodeEncoderOuter node member split tr F G = P.originalNodeEncoderOuter node member split tr F' G := by
  unfold originalNodeEncoderOuter
  rw [answer_row (F.step 0) (F'.step 0) (F.msg 0) (F'.msg 0) (F.raw 0) (F'.raw 0) row]

/-- Only the literal syndrome, inverse and eleven Bell rows enter the
original compressed node tail and its physically retired reports. -/
theorem originalNodeCiphertextTail_eq_of_rows {n : ℕ}
    (cap : ℕ) (F F' : NativePacketPathFields n) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (A : Matrix (Qubits n) (Qubits ambient) ℂ)
    (hRows : ∀ k : Fin 13, F.record (141+k.val) = F'.record (141+k.val)) :
    P.originalNodeCiphertextTail node member cap F s d A = P.originalNodeCiphertextTail node member cap F' s d A := by
  let K := A * (nativeOriginalSyndromePrepare (P.syndromePlace node member))ᴴ
  have hSyn := responsePauli_row (fun _ => nativeOriginalSyndromeSelector v cap)
    (F.step 141) (F'.step 141) (F.msg 141) (F'.msg 141) (F.raw 141) (F'.raw 141) K s (hRows 0)
  have hInv := answer_row (F.step 142) (F'.step 142) (F.msg 142) (F'.msg 142) (F.raw 142) (F'.raw 142) (hRows 1)
  unfold originalNodeCiphertextTail
  dsimp only
  change originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) (Equiv.refl _) (fun _ => (false,false)) d
        (answerOperator (F.step 142) (F.msg 142) (F.raw 142) *
          nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141) K (F.raw 141) s *
            (P.originalDecoderFullSyndromePrepare node member)ᴴ) = _
  rw [hSyn,hInv]
  unfold originalDecoderDirectOuter
  dsimp only
  let D := P.OriginalDecoderRetainedBasis node member
  let W := originalDecoderPrepareAt v D (Equiv.refl _)
  let G := answerOperator (F'.step 142) (F'.msg 142) (F'.raw 142) *
    nativePacketResponsePauli (F'.step 141) (nativeOriginalSyndromeSelector v cap) (F'.msg 141) K (F'.raw 141) s *
      (P.originalDecoderFullSyndromePrepare node member)ᴴ
  let left := originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) (Equiv.refl (Positions v)) (fun _ => (false,false))
  let right := originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F' 143) (Equiv.refl (Positions v)) (fun _ => (false,false))
  have hr : left.records 0 11 = right.records 0 11 := by
    rw [NativePacketReadPath.records_ofFn,NativePacketReadPath.records_ofFn]
    apply congrArg List.ofFn
    funext j
    let i : Fin 13 := ⟨2+j.val,by omega⟩
    change F.record (143+(0+j.val)) = F'.record (143+(0+j.val))
    have he : 143+(0+j.val) = 141+i.val := by dsimp only [i]; omega
    exact he.symm ▸ hRows i
  have h := nativeFixedDirectOperator_eq_of_records left right (fun _ _ => originalDecoderBellSelector v cap)
    (fun _ => rfl) (fun _ => rfl) W 0 11 d G hr
  change (left.fixedDirectPauliOperator W 0 11 d G).submatrix id _ =
    (right.fixedDirectPauliOperator W 0 11 d G).submatrix id _
  rw [h]

/-- The physical retired tail reports depend only on the emitted syndrome and Bell rows. -/
theorem originalPlacedTailReports_eq_of_rows (v : ℕ) {n : ℕ}
    (cap : ℕ) (F F' : NativePacketPathFields n)
    (rows : ∀ k : Fin 13, F.record (141+k.val) = F'.record (141+k.val)) :
    originalPlacedTailReports v cap F = originalPlacedTailReports v cap F' := by
  have raw (k : Fin 13) : List.ofFn (F.raw (141+k.val)) = List.ofFn (F'.raw (141+k.val)) :=
    congrArg (Prod.snd ∘ Prod.snd) (rows k)
  unfold originalPlacedTailReports originalNodeClippedRecord
  dsimp only
  congr 1
  · have h : List.ofFn (F.raw 141) = List.ofFn (F'.raw 141) := raw 0
    rw [h]
  · funext j
    let i : Fin 13 := ⟨2+j.1.val, by have h := j.1.isLt; omega⟩
    change nativeSingleBellRawEquiv v (fun k => ((List.ofFn (F.raw (143+j.1.val))).take cap).getD k.val false) = _
    have hClock : 141+i.val = 143+j.1.val := by dsimp only [i]; omega
    have h := raw i
    rw [hClock] at h
    change _ = nativeSingleBellRawEquiv v (fun k => ((List.ofFn (F'.raw (143+j.1.val))).take cap).getD k.val false)
    rw [h]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


