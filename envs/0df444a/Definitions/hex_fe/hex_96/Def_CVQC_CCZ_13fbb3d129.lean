-- Prove2me | Definitions.hex_fe.hex_96.Def_CVQC_CCZ_13fbb3d129
-- name    : CVQC_CCZ_13fbb3d129
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:42:27.3273+00:00
-- url     : https://prove2.me/theorems/fe966303-e511-5e2e-8f14-254e34b07dfb
-- title:
--   CCZ Native Original Node Tail History
-- statement:
--   - **CCZ Native Original Node Tail History.** The original syndrome, inverse, and Bell fields of a literal tail are exactly the fields of its adaptive Pauli history.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeTailHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeTailHistory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeTailHistory.lean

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

import Definitions.hex_c6.hex_90.Def_CVQC_CCZ_5e0678615e



set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev BW (v : ℕ) := 1*(3*7^v+3*7^v)

/-- The original syndrome, inverse, and Bell fields of a literal tail
are exactly the fields of its adaptive Pauli history. -/
theorem originalNodeAdaptiveTailFields_eq_on_joined_rows (v : ℕ) (P : Prover) (next : Transcript → Str)
    (start cap : ℕ) (prior : Transcript)
    (syn : Path P (start+141) 1) (inv : Path P (start+142) 1) (bell : Path P (start+143) 11)
    (q : OriginalDecoderPauliTape v) (hLength : start+154 ≤ P.steps.length) :
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let H := nativePacketProverPauliPathEquiv P (fun _ => BW v) (start+143) 11 (bell,q)
    let A := NativePacketPathFields.adaptive P next (start+141) 13
      (appendPath P (start+141) 1 12 syn (appendPath P (start+142) 1 11 inv bell)) prior
    let B := originalNodeAdaptiveTailFields v cap step next prior (originalSingleReply P (start+141) syn)
      (originalSingleReply P (start+142) inv) H
    ∀ j : Fin 13, A.record j = B.record (141+j.val) := by
  intro step H A B j
  let synWord := originalSingleReply P (start+141) syn
  let invWord := originalSingleReply P (start+142) inv
  let pastSyn := prior++[(next prior,List.ofFn synWord)]
  let pastInv := pastSyn++[(next pastSyn,List.ofFn invWord)]
  let r1 : RoundRecord P.n := (some (step 141),next prior,List.ofFn synWord)
  let r2 : RoundRecord P.n := (some (step 142),next pastSyn,List.ofFn invWord)
  let bRecords := adaptiveRecords P next (start+143) 11 bell pastInv
  have hSyn : adaptiveRecords P next (start+141) 1 syn prior = [r1] := by
    have h := originalSingleReply_records P next (start+141) syn prior
    have hStep : P.steps[start+141]? = some (step 141) := by
      simp only [step,nativePacketProverStep,List.getElem?_eq_getElem
        (show start+141 < P.steps.length by omega),Option.getD_some]
    rwa [hStep] at h
  have hInv : adaptiveRecords P next (start+142) 1 inv pastSyn = [r2] := by
    have h := originalSingleReply_records P next (start+142) inv pastSyn
    have hStep : P.steps[start+142]? = some (step 142) := by
      simp only [step,nativePacketProverStep,List.getElem?_eq_getElem
        (show start+142 < P.steps.length by omega),Option.getD_some]
    rwa [hStep] at h
  have hAll :
      adaptiveRecords P next (start+141) 13
        (appendPath P (start+141) 1 12 syn (appendPath P (start+142) 1 11 inv bell)) prior =
      r1 :: r2 :: bRecords := by
    rw [adaptiveRecords_appendPath P next (start+141) 1 12,hSyn]
    have hPastSyn : prior++[r1].map Prod.snd = pastSyn := rfl
    rw [hPastSyn]
    change [r1] ++ adaptiveRecords P next (start+142) 12 (appendPath P (start+142) 1 11 inv bell) pastSyn = _
    rw [adaptiveRecords_appendPath P next (start+142) 1 11,hInv]
    rfl
  have hA : A.record j = (r1 :: r2 :: bRecords).getD j (none,[],[]) := by
    have h := NativePacketPathFields.adaptive_record_eq_getD P next (start+141) 13
      (appendPath P (start+141) 1 12 syn (appendPath P (start+142) 1 11 inv bell)) prior
      (by omega) j j.isLt
    rw [hAll] at h
    exact h
  have hB := originalNodeAdaptiveTailFields_syndrome_inverse v cap step next prior synWord invWord H
  by_cases h0 : j.val = 0
  · have ha : A.record j = r1 := hA.trans (by rw [h0]; rfl)
    have hb : B.record (141+j.val) = r1 := by
      rw [h0,Nat.add_zero]
      change (some (step 141),B.msg 141,List.ofFn (B.raw 141)) = _
      rw [hB.1,hB.2.1]
      rfl
    exact ha.trans hb.symm
  by_cases h1 : j.val = 1
  · have ha : A.record j = r2 := hA.trans (by rw [h1]; rfl)
    have hb : B.record (141+j.val) = r2 := by
      rw [h1]
      change (some (step 142),B.msg 142,List.ofFn (B.raw 142)) = _
      rw [hB.2.2.1,hB.2.2.2]
      rfl
    exact ha.trans hb.symm
  let i : Fin 11 := ⟨j.val-2,by omega⟩
  have hj : j.val = 2+i.val := by dsimp only [i]; omega
  have hIndex : (r1 :: r2 :: bRecords).getD j (none,[],[]) = bRecords.getD i (none,[],[]) := by
    rw [hj]
    exact by simp only [Nat.add_comm 2 i.val,List.getD_cons_succ]
  have hBell : (originalNodeFieldSuffix B 143) =
      originalDecoderAdaptiveFields v cap (fun j => step (143+j)) next pastInv H :=
    originalNodeAdaptiveTailFields_bell v cap step next prior synWord invWord H
  let model := nativePacketHistoryReadPath (fun _ => BW v) (fun j => step (143+j)) next pastInv (total := 11) H
    (fun _ _ => originalDecoderBellSelector v cap) (fun _ => ∅)
  have hRecords : model.records 0 11 = bRecords := by
    have aux (bellStep : ℕ → RoundStep P.n) (hStep : bellStep = fun j => nativePacketProverStep P (start+143+j))
        (hist : NativePacketPauliHistory (fun _ => BW v) bellStep 11) (hHist : HEq hist H) :
        (nativePacketHistoryReadPath (fun _ => BW v) bellStep next pastInv hist
          (fun _ _ => originalDecoderBellSelector v cap) (fun _ => ∅)).records 0 11 = bRecords := by
      subst bellStep
      cases hHist
      exact nativePacketHistoryReadPath_adaptive_records P (fun _ => BW v) (start+143) 11 next pastInv bell q
        (by omega) (fun _ _ => originalDecoderBellSelector v cap) (fun _ => ∅)
    exact aux (fun j => step (143+j)) (by funext j; simp only [step,Nat.add_assoc]) H (by rfl)
  have hClock : 141+j.val = 143+i.val := by omega
  have hm : B.record (141+j.val) = bRecords.getD i (none,[],[]) := by
    rw [hClock]
    have he := congrArg (fun F : NativePacketPathFields P.n => F.record i) hBell
    change B.record (143+i.val) =
      (some (model.step i),model.msg i,List.ofFn (model.raw i)) at he
    rw [he,← hRecords,NativePacketReadPath.records_ofFn]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
    let fields : NativePacketPathFields P.n := ⟨model.step,model.msg,model.raw⟩
    change fields.record i = fields.record (0+i.val)
    exact congrArg fields.record (Nat.zero_add i.val).symm
  exact hA.trans (hIndex.trans hm.symm)

/-- Passing the first encoder row to the reference instrument keeps its
original response and public command. -/
theorem originalNodeEncoderFields_on_joined_rows (P : Prover) (next : Transcript → Str) (start rest : ℕ)
    (first : Path P start 1) (tail : Path P (start+1) rest) (prior : Transcript) (hLength : start+(1+rest) ≤ P.steps.length) :
    let F := NativePacketPathFields.adaptive P next start (1+rest) (appendPath P start 1 rest first tail) prior
    let step := nativePacketProverStep P start
    let word := originalSingleReply P start first
    let R : NativePacketPathFields P.n := ⟨fun _ => step,fun _ => next prior,fun _ => word⟩
    F.record 0 = R.record 0 ∧ prior++(adaptiveRecords P next start 1 first prior).map Prod.snd =
      prior++[(next prior,List.ofFn word)] := by
  intro F step word R
  have hFirst := originalSingleReply_records P next start first prior
  have hRow : adaptiveRecords P next start 1 first prior = [R.record 0] := by
    have he : P.steps[start]? = some step := by
      simp only [step,nativePacketProverStep,List.getElem?_eq_getElem (show start < P.steps.length by omega),Option.getD_some]
    rwa [he] at hFirst
  constructor
  · have h := NativePacketPathFields.adaptive_record_eq_getD P next start (1+rest)
      (appendPath P start 1 rest first tail) prior hLength 0 (by omega)
    have hJoin := adaptiveRecords_appendPath P next start 1 rest first tail prior
    dsimp only at hJoin
    rw [hJoin,hRow] at h
    exact h
  · rw [hFirst]
    rfl

end QSampVerif.TriorthogonalCCZ


