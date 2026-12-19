-- Prove2me | Definitions.hex_b5.hex_45.Def_CVQC_Cryptography_ac11a7d919
-- name    : CVQC_Cryptography_ac11a7d919
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:51:51.03778+00:00
-- url     : https://prove2.me/theorems/b545a592-465f-58dd-bd99-b1ebb5869e0a
-- title:
--   Physical row order of distilled ciphertext packet keys
-- statement:
--   - **Distilled Packet Keys.** Restrict a replayed key bank to one ciphertext packet in its original physical row order.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeDistilledPacketKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistilledPacketKeys.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistilledPacketKeys.lean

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

import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110



set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode PauliBinary
  TriorthogonalCCZ

/-- Restrict a replayed key bank to one ciphertext packet in its original
physical row order. -/
def distillationReplayPacketKey {v blocks : ℕ} (pattern : Fin (blocks*(3*7^v)) → Bool)
    (bank : List (Str × List Str)) (first height : ℕ) (block : Fin blocks) : Pad (Positions v) :=
  let k := distillationReplayKey pattern (terminalDistillationLeaves bank) first height
  ⟨fun j => k.1 (finProdFinEquiv (block,finProdFinEquiv j)),
    fun j => k.2 (finProdFinEquiv (block,finProdFinEquiv j))⟩

/-- Reconstruct both Pauli masks of a retained ciphertext using the exact
terminal records of its original leaves. Height zero reads one CCZ leaf
directly. A uniform block orientation is the public one for that packet. -/
theorem nativeDistillationPacketKeys_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v blocks : ℕ} (pattern : Fin (blocks*(3*7^v)) → Bool) (bank : List (Str × List Str))
      (first height : ℕ) (block : Fin blocks) (basis : Bool),
      first+4^height ≤ bank.length →
      (∀ leaf ∈ bank, blocks*(3*7^v) ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      (∀ j : Fin (3*7^v), pattern (finProdFinEquiv (block,j)) = basis) →
      f (tup [unary (3*7^v),unary first,unary (4^height),unary block.val,distillationKeyRecords bank,[basis]]) =
        nativePacketKey (distillationReplayPacketKey pattern bank first height block) := by
  obtain ⟨column,hColumn,hc⟩ := nativeDistillationReplayKeyColumn_polytime
  obtain ⟨address,hAddress,ha⟩ := add (mul (argument (0 : Fin 3)) (argument 1)) (argument 2)
  choose pick hPick hP using (fun axis : Fin 2 => FiniteStateReadout.bounded_polytime 2
    (fun w : Str => [w.getD axis.val false]))
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let item (j : Fin 6) := field j ∘ outer 0
  have hItem (j : Fin 6) : PolyTimeComputable (item j) := (hField j).comp (hOuter 0)
  let position (w : Str) := address (tup [item 3 w,item 0 w,outer 1 w])
  have hPosition : PolyTimeComputable position := by
    apply hAddress.comp
    apply tuple_polytime [item 3,item 0,outer 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hItem 3
    · exact hItem 0
    · exact hOuter 1
  let args (w : Str) := tup [item 1 w,item 2 w,position w,item 4 w,item 5 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [item 1,item 2,position,item 4,item 5]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hItem 1
    · exact hItem 2
    · exact hPosition
    · exact hItem 4
    · exact hItem 5
  let emit (axis : Fin 2) := pick axis ∘ column ∘ args
  have hEmit (axis : Fin 2) : PolyTimeComputable (emit axis) := (hPick axis).comp (hColumn.comp hArgs)
  choose loop hLoop hl using (fun axis : Fin 2 => NativeTemplateStream.indexedRows_polytime (hEmit axis))
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  let scan (axis : Fin 2) (w : Str) := loop axis (tup [identity w,field 0 w])
  have hScan (axis : Fin 2) : PolyTimeComputable (scan axis) := (hLoop axis).comp (hIdentity.tup2 (hField 0))
  refine ⟨fun w => tup [scan 0 w,scan 1 w],(hScan 0).tup2 (hScan 1),?_⟩
  intro v blocks pattern bank first height block basis hFit hWidths hDigits hPattern
  let n := 3*7^v
  let key := distillationReplayKey pattern (terminalDistillationLeaves bank) first height
  let a : Fin 6 → Str := ![unary n,unary first,unary (4^height),unary block.val,distillationKeyRecords bank,[basis]]
  let inputWord := tup (List.ofFn a)
  let word (axis : Fin 2) := if axis = 0 then key.1 else key.2
  have hAt (axis : Fin 2) (j : Fin n) : emit axis (tup [inputWord,unary j.val]) =
      [decide (word axis (finProdFinEquiv (block,j)) = 1)] := by
    let w := tup [inputWord,unary j.val]
    let k := (finProdFinEquiv : Fin blocks × Fin n ≃ Fin (blocks*n)) (block,j)
    have h0 : outer 0 w = inputWord := hO 0 ![inputWord,unary j.val]
    have h1 : outer 1 w = unary j.val := hO 1 ![inputWord,unary j.val]
    have hI (i : Fin 6) : item i w = a i := (congrArg (field i) h0).trans (hF i a)
    have hPos : position w = unary k.val := by
      change address (tup [item 3 w,item 0 w,outer 1 w]) = _
      rw [hI,hI,h1]
      refine (ha ![block.val,n,j.val]).trans (congrArg unary ?_)
      change block.val*n+j.val = j.val+n*block.val
      ac_rfl
    have hArgs' : args w = tup [unary first,unary (4^height),unary k.val,distillationKeyRecords bank,[pattern k]] := by
      change tup [item 1 w,item 2 w,position w,item 4 w,item 5 w] = _
      rw [hI,hI,hI,hI,hPos,show pattern k = basis from hPattern j]
      rfl
    change pick axis (column (args w)) = _
    rw [hArgs']
    have hKey : column (tup [unary first,unary (4^height),unary k.val,distillationKeyRecords bank,[pattern k]]) =
        [decide (key.1 k = 1),decide (key.2 k = 1)] := hc pattern bank first height k hFit hWidths hDigits
    rw [hKey,hP _ _ (by simp)]
    fin_cases axis <;> rfl
  have hScanSpec (axis : Fin 2) : scan axis inputWord =
      wordStr (fun j : Fin n => word axis (finProdFinEquiv (block,j))) := by
    change loop axis (tup [identity inputWord,field 0 inputWord]) = _
    have hId : identity inputWord = inputWord := by simp [identity,StringTransducers.rewriteBits]
    rw [hId,show field 0 inputWord = unary n from hF 0 a,hl,← TicketRows.finRange_values,List.flatMap_map]
    change (List.finRange n).flatMap (fun j => emit axis (tup [inputWord,unary j.val])) = _
    rw [List.flatMap_congr (fun j _ => hAt axis j),wordStr,List.ofFn_eq_map,List.map_eq_flatMap]
  change tup [scan 0 inputWord,scan 1 inputWord] = _
  rw [hScanSpec,hScanSpec]
  change tup [wordStr (fun j : Fin n => key.1 (finProdFinEquiv (block,j))),
    wordStr (fun j : Fin n => key.2 (finProdFinEquiv (block,j)))] = _
  unfold nativePacketKey distillationReplayPacketKey
  dsimp only
  congr 1
  simp only [flatTrapReport,Function.comp_def,Equiv.apply_symm_apply]
  rfl

end QSampVerif.Distillation


