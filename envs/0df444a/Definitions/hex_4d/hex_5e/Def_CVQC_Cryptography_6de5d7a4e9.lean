-- Prove2me | Definitions.hex_4d.hex_5e.Def_CVQC_Cryptography_6de5d7a4e9
-- name    : CVQC_Cryptography_6de5d7a4e9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:32:41.420321+00:00
-- url     : https://prove2.me/theorems/4d5ec80f-cc78-551f-84ef-7a55b1b79ee2
-- title:
--   Distillation Key Column
-- statement:
--   - **Distillation Key Column.** One terminal row contains its two Pauli digits immediately after the native MBQC phase downgrade.
--   - **Syndrome Cipher Factor.** Product of the independent syndrome ancilla ciphertext columns in the basis chart used by the actual 78-packet register.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeDistillationKeyColumn](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationKeyColumn.lean), [Lem_QSampVerif_NativeSyndromeCipherFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSyndromeCipherFactor.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationKeyColumn.lean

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

import Definitions.hex_f7.hex_ed.Def_CVQC_QuantumCircuits_d1ce3bc019
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationKeyColumn


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- One terminal row contains its two Pauli digits immediately after the
native MBQC phase downgrade. -/
def terminalPauliDigit (axis : Fin 2) (w : Str) : ZMod 2 :=
  (w.getD axis.val false).toNat

def terminalDistillationLeaves {n : ℕ} (bank : List (Str × List Str)) (i : ℕ) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  let word (j : Fin n) := (bank.getD i ([],[])).2.getD j.val []
  (fun j => terminalPauliDigit 0 (word j),fun j => terminalPauliDigit 1 (word j))

def distillationKeyRecords (bank : List (Str × List Str)) : Str :=
  tup (bank.map fun leaf => tup [leaf.1,tup leaf.2])

theorem distillationKeyRecords_injective : Function.Injective distillationKeyRecords := by
  unfold distillationKeyRecords
  apply Function.Injective.comp HNTest.tup_inj
  apply List.map_injective_iff.mpr
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have he := HNTest.tup_inj h
  change [a,tup b] = [c,tup d] at he
  simp only [List.cons.injEq,and_true] at he
  exact Prod.ext he.1 (HNTest.tup_inj he.2)

private theorem cvqcPrivate1_terminalDigit_polytime (axis : Fin 2) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ w : Str, w.length ≤ 2 → f w = [decide (terminalPauliDigit axis w = 1)] := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [w.getD axis.val false])
  refine ⟨f,hf,fun w hw => ?_⟩
  rw [h w hw]
  have hDigit (b : Bool) : b = decide ((b.toNat : ZMod 2) = 1) := by decide +revert
  exact congrArg (fun b => [b]) (hDigit (w.getD axis.val false))

private theorem cvqcPrivate1_terminalKeyAxisTable_polytime (axis : Fin 2) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (bank : List (Str × List Str)) first count coordinate,
      first+count ≤ bank.length →
      (∀ j : Fin bank.length, coordinate < bank[j].2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      f (tup [unary first,unary count,unary coordinate,distillationKeyRecords bank]) =
        tup ((List.range count).map fun i =>
          [decide (terminalPauliDigit axis ((bank.getD (first+i) ([],[])).2.getD coordinate []) = 1)]) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨read,hRead,hr⟩ := cvqcPrivate1_terminalDigit_polytime axis
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let offset (w : Str) := field 0 (pair 0 w) ++ pair 1 w
  have hOffset : PolyTimeComputable offset := ((hField 0).comp (hPair 0)).append (hPair 1)
  let leaf (w : Str) := lookup (tup [offset w,field 3 (pair 0 w)])
  have hLeaf : PolyTimeComputable leaf := hLookup.comp (hOffset.tup2 ((hField 3).comp (hPair 0)))
  let digit (w : Str) := lookup (tup [field 2 (pair 0 w),pair 1 (leaf w)])
  have hDigit : PolyTimeComputable digit := hLookup.comp (((hField 2).comp (hPair 0)).tup2 ((hPair 1).comp hLeaf))
  let emit := selfDelim ∘ read ∘ digit
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hRead.comp hDigit)
  obtain ⟨loop,hLoop,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [same w,field 1 w]),hLoop.comp (hSame.tup2 (hField 1)),?_⟩
  intro bank first count coordinate hFit hRow hSmall
  let records := bank.map fun leaf => tup [leaf.1,tup leaf.2]
  let a : Fin 4 → Str := ![unary first,unary count,unary coordinate,tup records]
  let hdr := tup (List.ofFn a)
  have hCount : field 1 hdr = unary count := hF 1 a
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hAt (i : ℕ) (hi : i < count) :
      emit (tup [hdr,unary i]) =
        selfDelim [decide (terminalPauliDigit axis ((bank.getD (first+i) ([],[])).2.getD coordinate []) = 1)] := by
    let w := tup [hdr,unary i]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary i]
    have h1 : pair 1 w = unary i := hP 1 ![hdr,unary i]
    have hIndex : offset w = unary (first+i) := by
      change field 0 (pair 0 w) ++ pair 1 w = _
      rw [h0,h1,show field 0 hdr = unary first from hF 0 a]
      exact (List.replicate_add first i true).symm
    have hIx : first+i < bank.length := (Nat.add_lt_add_left hi first).trans_le hFit
    let j : Fin bank.length := ⟨first+i,hIx⟩
    let current := bank[j]
    have hLeaf' : leaf w = tup [current.1,tup current.2] := by
      change lookup (tup [offset w,field 3 (pair 0 w)]) = _
      rw [hIndex,h0,show field 3 hdr = tup records from hF 3 a,hl _ _ (by simpa [records] using hIx)]
      simp only [records,List.getElem_map]
      rfl
    have hR : coordinate < current.2.length := hRow j
    let word := current.2[coordinate]
    have hDigit' : digit w = word := by
      change lookup (tup [field 2 (pair 0 w),pair 1 (leaf w)]) = _
      rw [h0,show field 2 hdr = unary coordinate from hF 2 a,hLeaf',
        show pair 1 (tup [current.1,tup current.2]) = tup current.2 from hP 1 ![current.1,tup current.2],hl _ _ hR]
    have hw : word.length ≤ 2 := hSmall current (List.getElem_mem hIx) word (List.getElem_mem hR)
    change selfDelim (read (digit w)) = _
    rw [hDigit',hr _ hw,List.getD_eq_getElem _ _ hIx]
    change selfDelim [decide (terminalPauliDigit axis word = 1)] =
      selfDelim [decide (terminalPauliDigit axis (current.2.getD coordinate []) = 1)]
    rw [List.getD_eq_getElem _ _ hR]
  change loop (tup [same hdr,field 1 hdr]) = _
  rw [hSame',hCount,hs,List.flatMap_congr (fun i hi => hAt i (List.mem_range.mp hi))]
  simp only [tup,List.flatMap_map]

/-- Compute one full X/Z key column of the surviving subtree directly
from the actual terminal leaf records and the public basis flag. -/
theorem nativeDistillationReplayKeyColumn_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n : ℕ} (pattern : Fin n → Bool) (bank : List (Str × List Str)) (first height : ℕ) (i : Fin n),
      first+4^height ≤ bank.length →
      (∀ leaf ∈ bank, n ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      let key := distillationReplayKey pattern (terminalDistillationLeaves bank) first height
      f (tup [unary first,unary (4^height),unary i.val,distillationKeyRecords bank,[pattern i]]) =
        [decide (key.1 i = 1),decide (key.2 i = 1)] := by
  choose digits hDigits hd using cvqcPrivate1_terminalKeyAxisTable_polytime
  obtain ⟨sum,hSum,hs⟩ := distillationSurvivorSum_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let keyArgs (w : Str) := tup [field 0 w,field 1 w,field 2 w,field 3 w]
  have hKeyArgs : PolyTimeComputable keyArgs := by
    apply tuple_polytime [field 0,field 1,field 2,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hField _
  let stride (axis : Fin 2) (b : Bool) : ℕ := if b = (axis == 0) then 1 else 2
  choose steer hSteer hSt using (fun axis : Fin 2 => FiniteStateReadout.bounded_polytime 1
    (fun w => unary (stride axis (w.getD 0 false))))
  let parameters (axis : Fin 2) (w : Str) := tup [field 1 w,steer axis (field 4 w),digits axis (keyArgs w)]
  have hParams (axis : Fin 2) : PolyTimeComputable (parameters axis) := by
    apply tuple_polytime [field 1,steer axis ∘ field 4,digits axis ∘ keyArgs]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact (hSteer axis).comp (hField 4)
    · exact (hDigits axis).comp hKeyArgs
  refine ⟨fun w => sum (parameters 0 w) ++ sum (parameters 1 w),(hSum.comp (hParams 0)).append (hSum.comp (hParams 1)),?_⟩
  intro n pattern bank first height i hFit hWidths hSmall key
  let a : Fin 5 → Str := ![unary first,unary (4^height),unary i.val,distillationKeyRecords bank,[pattern i]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hArgs : keyArgs w = tup [unary first,unary (4^height),unary i.val,distillationKeyRecords bank] := by
    change tup [field 0 w,field 1 w,field 2 w,field 3 w] = _
    rw [hA 0,hA 1,hA 2,hA 3]
    rfl
  let value (axis : Fin 2) (j : ℕ) :=
    terminalPauliDigit axis ((bank.getD (first+j) ([],[])).2.getD i.val [])
  have hAt (axis : Fin 2) : sum (parameters axis w) =
      [decide (((distillationSurvivorOffsets (stride axis (pattern i)) height).map (value axis)).sum = 1)] := by
    have hStr : steer axis (field 4 w) = unary (stride axis (pattern i)) := by
      rw [hA 4,show a 4 = [pattern i] from rfl,hSt axis _ (by simp)]
      rfl
    change sum (tup [field 1 w,steer axis (field 4 w),digits axis (keyArgs w)]) = _
    rw [hA 1,hStr,hArgs,hd axis bank first (4^height) i.val hFit (fun j =>
      i.isLt.trans_le (hWidths _ (List.getElem_mem j.isLt))) hSmall]
    exact hs height _ (value axis) (by unfold stride; split <;> decide) (by unfold stride; split <;> decide)
  change sum (parameters 0 w) ++ sum (parameters 1 w) = _
  rw [hAt 0,hAt 1]
  cases h : pattern i <;> simp [key,distillationReplayKey,h,value,terminalDistillationLeaves,stride]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSyndromeCipherFactor


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped BigOperators

/-- Product of the independent syndrome ancilla ciphertext columns in the
basis chart used by the actual 78-packet register. -/
noncomputable def syndromeFreshColumn {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
    (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 3, encrypt π ((syndromeReportKeys keys).2 j c)
    (encodeWithTraps v (fun b (_ : Unit) => hadamard b false)) (x j c) ()) *
  (∏ j : Fin 3, ∏ c : Fin 9, encrypt π ((syndromeReportKeys keys).1 j c)
    (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)) (z j c) ())

/-- Evaluate a loaded syndrome basis amplitude as independent initialized
ancillas times the original 42-packet ciphertext value. -/
theorem initializedSyndrome_cipher_apply {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 78) (φ : Qubits 42 → Ref → ℂ) (a : RegisterBasis v 78) (r : Ref) :
    let w := syndromeRegisterBasis (Report v) a
    encodeRegister v 78 π keys (initializedSyndromeState φ) a r =
      encodeRegister v 42 π (syndromeDataKeys keys) φ w.1 r * syndromeFreshColumn π keys w.2.1 w.2.2 := by
  intro w
  let S := syndromeRegisterBasis (Report v)
  let x := (∏ j : Fin 3, ∏ c : Fin 3, encrypt π ((syndromeReportKeys keys).2 j c)
    (encodeWithTraps v (fun b (_ : Unit) => hadamard b false)) (w.2.1 j c) ())
  let z := (∏ j : Fin 3, ∏ c : Fin 9, encrypt π ((syndromeReportKeys keys).1 j c)
    (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)) (w.2.2 j c) ())
  let d := encodeRegister v 42 π (syndromeDataKeys keys) φ w.1 r
  have hS : S.symm (w.1,w.2.1,w.2.2) = a := S.symm_apply_apply a
  calc
    _ = encodeRegister v 78 π keys (initializedSyndromeState φ) (S.symm (w.1,w.2.1,w.2.2)) r :=
      congrArg (fun b => encodeRegister v 78 π keys (initializedSyndromeState φ) b r) hS.symm
    _ = d * x * z := initializedSyndrome_cipher_product (v := v) (Ref := Ref) π keys φ w.1 w.2.1 w.2.2 r
    _ = d * (x * z) := mul_assoc _ _ _

end QSampVerif.TriorthogonalCCZ

end


