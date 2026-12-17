-- Prove2me | Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
-- name    : CVQC_Authentication_838a0334e1
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:14:49.111366+00:00
-- url     : https://prove2.me/theorems/7f83e4e9-1e41-535a-8fda-36147aa17ea6
-- title:
--   Trap Report Readout
-- statement:
--   - **Trap Report Readout.** Once the chosen trap bin and data bin are in plaintext order, accept only zero trap outcomes and run the strict decoder on the data bin.
--   - **Trap Report Permutation.** Extract exactly one bin's addresses from the full private permutation chart used by the verifier throughout authenticated evaluation.
--   - **Pauli Depolarization.** Average applying a native Pauli word with applying the identity.
--   - **Packet Pauli History.** Rewriting the output basis by an equivalence preserves the carried ciphertext trace mass.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeTrapReportReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTrapReportReadout.lean), [Lem_QSampVerif_NativeTrapReportPermutation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTrapReportPermutation.lean), [Lem_QSampVerif_NativePauliDepolarization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePauliDepolarization.lean), [Lem_QSampVerif_NativePacketPauliHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliHistory.lean), [Lem_QSampVerif_NativePacketPauliTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliTwirl.lean), [Lem_QSampVerif_NativeQPIPPauliPreparationTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPPauliPreparationTail.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTrapReportReadout.lean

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

import Definitions.hex_39.hex_f6.Def_CVQC_Authentication_631afe3e63
import Definitions.hex_0f.hex_6c.Def_CVQC_Authentication_56177f1584
import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_23.hex_28.Def_CVQC_GraphState_0ae491a5fc


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTrapReportReadout


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic PauliBinary

private theorem cvqcPrivate1_binaryZeroCheck_polytime : PolyTimeComputable (fun w : Str => unary ((w.all (!·)).toNat)) := by
  let advance (seen : Bool) (bit : Bool) := seen && !bit
  have h (w : Str) (s : Bool) : w.foldl advance s = (s && w.all (!·)) := by
    induction w generalizing s with
    | nil => simp
    | cons b bs ih => simp [advance,ih,Bool.and_assoc]
  have hEq : (fun w : Str => unary ((w.foldl advance true).toNat)) = (fun w : Str => unary ((w.all (!·)).toNat)) := by
    funext w
    simp [h]
  exact hEq ▸ FiniteStateReadout.polytime advance (fun s => unary s.toNat) true

private theorem cvqcPrivate1_wordStr_zeroCheck_iff {n : ℕ} (w : Fin n → ZMod 2) : (wordStr w).all (!·) = true ↔ w = 0 := by
  have hBit : ∀ a : ZMod 2, (!decide (a = 1)) = true ↔ a = 0 := by decide
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact (hBit (w i)).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · rintro rfl b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact (hBit _).mpr rfl

open Classical in
/-- Once the chosen trap bin and data bin are in plaintext order, accept
only zero trap outcomes and run the strict decoder on the data bin. -/
private theorem cvqcPrivate1_checkedSteaneDataTrap_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (data traps : Fin (7^v) → ZMod 2),
      f (tup [unary (7^v),wordStr data,wordStr traps]) =
        encOptBool (if traps = 0 then strictDecZ (Steane.checks v) data else none) := by
  obtain ⟨read,hRead,hr⟩ := Steane.strictSteaneReadout_polytime
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let index (w : Str) := unary ((field 2 w).all (!·)).toNat
  have hIndex : PolyTimeComputable index := cvqcPrivate1_binaryZeroCheck_polytime.comp (hField 2)
  let bad := StringTransducers.rewriteBits (encOptBool none) [] (fun _ => [])
  have hBad : PolyTimeComputable bad := StringTransducers.rewriteBits_polytime ..
  let good (w : Str) := read (tup [field 0 w,field 1 w])
  have hGood : PolyTimeComputable good := hRead.comp ((hField 0).tup2 (hField 1))
  refine ⟨fun w => pick (tup [index w,tup [bad w,good w]]),hPick.comp (hIndex.tup2 (hBad.tup2 hGood)),?_⟩
  intro v data traps
  let a : Fin 3 → Str := ![unary (7^v),wordStr data,wordStr traps]
  let w := tup (List.ofFn a)
  have hA (i : Fin 3) : field i w = a i := hF i a
  have hBadEq : bad w = encOptBool none := by
    have h : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [bad,StringTransducers.rewriteBits,h,List.append_nil]
  have hGoodEq : good w = encOptBool (strictDecZ (Steane.checks v) data) := by
    change read (tup [field 0 w,field 1 w]) = _
    rw [show field 0 w = unary (7^v) from hA 0,show field 1 w = wordStr data from hA 1]
    exact (hr v data).1
  change pick (tup [index w,tup [bad w,good w]]) = _
  rw [hBadEq,hGoodEq]
  by_cases he : traps = 0
  · have hi : index w = unary 1 := by
      change unary ((field 2 w).all (!·)).toNat = _
      rw [show field 2 w = wordStr traps from hA 2,(cvqcPrivate1_wordStr_zeroCheck_iff traps).mpr he]
      rfl
    rw [hi,if_pos he]
    exact hk _ 1 (by change 1 < 2; decide)
  · have hi : index w = unary 0 := by
      change unary ((field 2 w).all (!·)).toNat = _
      have h : (wordStr traps).all (!·) = false := Bool.eq_false_iff.mpr (he ∘ (cvqcPrivate1_wordStr_zeroCheck_iff traps).mp)
      rw [show field 2 w = wordStr traps from hA 2,h]
      rfl
    rw [hi,if_neg he]
    exact hk _ 0 (by change 0 < 2; decide)

/-- The original physical report addresses of one logical data or trap bin. -/
def trapBinAddress {v : ℕ} (π : Equiv.Perm (Positions v)) (bin : Fin 3) : Fin (7^v) → Fin (3*7^v) :=
  fun i => finProdFinEquiv (π (bin,i))

private def cvqcPrivate1_unpackTrapBin {v : ℕ} (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (pad : Pad (Positions v)) (raw : Report v) (bin : Fin 3) : Fin (7^v) → ZMod 2 :=
  fun i => (raw + B.flipMask pad) (π (bin,i))

private theorem cvqcPrivate1_decodedBin_formula {v : ℕ} (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (pad : Pad (Positions v)) (raw : Report v) (bin : Fin 3) :
    (fun i => flatTrapReport raw (trapBinAddress π bin i) +
      flatTrapReport (B.flipMask pad) (trapBinAddress π bin i)) = cvqcPrivate1_unpackTrapBin B π pad raw bin := by
  funext i
  simp [flatTrapReport,trapBinAddress,cvqcPrivate1_unpackTrapBin]

private theorem cvqcPrivate1_decode_of_plainBins {v : ℕ} (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (pad : Pad (Positions v)) (raw : Report v) :
    B.decode v π pad raw = (if cvqcPrivate1_unpackTrapBin B π pad raw B.trapSlot = 0
      then strictDecZ (Steane.checks v) (cvqcPrivate1_unpackTrapBin B π pad raw 0) else none) := by
  cases B with
  | z =>
    have he : zeroTraps (rawZIndex π pad raw) ↔ cvqcPrivate1_unpackTrapBin .z π pad raw 1 = 0 := by
      rw [funext_iff]
      rfl
    simp only [MeasurementBasis.decode,decodeRawZ,he,MeasurementBasis.trapSlot]
    rfl
  | x =>
    have he : plusPart (rawXIndex π pad raw) = cvqcPrivate1_unpackTrapBin .x π pad raw 2 := rfl
    simp only [MeasurementBasis.decode,decodeRawX,he,MeasurementBasis.trapSlot]
    exact congrArg (fun d : Decidable (cvqcPrivate1_unpackTrapBin .x π pad raw 2 = 0) =>
      @ite (Option Bool) _ d (strictDecZ (Steane.checks v) (cvqcPrivate1_unpackTrapBin .x π pad raw 0)) none) (Subsingleton.elim _ _)

/-- Verify the original physical X or Z report. The two selected address
lists come from the same permutation and the mask is the actual pad
component that flips this report's basis. -/
theorem nativeTrapReportReadout_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (B : MeasurementBasis) (π : Equiv.Perm (Positions v)) (pad : Pad (Positions v)) (raw : Report v),
      f (tup [unary (7^v),wireList (List.ofFn (trapBinAddress π 0)),
        wireList (List.ofFn (trapBinAddress π B.trapSlot)),wordStr (flatTrapReport raw),
        wordStr (flatTrapReport (B.flipMask pad))]) = encOptBool (B.decode v π pad raw) := by
  obtain ⟨unpad,hUnpad,hu⟩ := permutedPauliReport_polytime
  obtain ⟨decode,hDecode,hd⟩ := cvqcPrivate1_checkedSteaneDataTrap_polytime
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let pieces (i : Fin 5) (w : Str) := tup [field i w,field 3 w,field 4 w,field 0 w]
  have hPieces (i : Fin 5) : PolyTimeComputable (pieces i) := by
    apply tuple_polytime [field i,field 3,field 4,field 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hField _
  let packet (w : Str) := tup [field 0 w,unpad (pieces 1 w),unpad (pieces 2 w)]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [field 0,unpad ∘ pieces 1,unpad ∘ pieces 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hUnpad.comp (hPieces 1)
    · exact hUnpad.comp (hPieces 2)
  refine ⟨decode ∘ packet,hDecode.comp hPacket,?_⟩
  intro v B π pad raw
  let data := trapBinAddress π 0
  let traps := trapBinAddress π B.trapSlot
  let rawWord := wordStr (flatTrapReport raw)
  let maskWord := wordStr (flatTrapReport (B.flipMask pad))
  let a : Fin 5 → Str := ![unary (7^v),wireList (List.ofFn data),wireList (List.ofFn traps),rawWord,maskWord]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hBin (i : Fin 5) (bin : Fin 3) (hi : field i w = wireList (List.ofFn (trapBinAddress π bin))) :
      unpad (pieces i w) = wordStr (cvqcPrivate1_unpackTrapBin B π pad raw bin) := by
    change unpad (tup [field i w,field 3 w,field 4 w,field 0 w]) = _
    rw [hi,show field 3 w = rawWord from hA 3,show field 4 w = maskWord from hA 4,show field 0 w = unary (7^v) from hA 0]
    exact (hu (trapBinAddress π bin) (flatTrapReport raw) (flatTrapReport (B.flipMask pad))).trans
      (congrArg wordStr (cvqcPrivate1_decodedBin_formula B π pad raw bin))
  change decode (tup [field 0 w,unpad (pieces 1 w),unpad (pieces 2 w)]) = _
  rw [show field 0 w = unary (7^v) from hA 0,hBin 1 0 (hA 1),hBin 2 B.trapSlot (hA 2),hd,← cvqcPrivate1_decode_of_plainBins]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTrapReportPermutation


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic PauliBinary

private theorem cvqcPrivate2_trapBinAddress_slice {v : ℕ} (π : Equiv.Perm (Positions v)) (bin : Fin 3) :
    ((List.ofFn (flatTrapPermutation π)).drop (bin.val*7^v)).take (7^v) = List.ofFn (trapBinAddress π bin) := by
  let n := 7^v
  let addresses := List.ofFn (flatTrapPermutation π)
  change ((addresses.drop (bin.val*n)).take n) = _
  have hSize : bin.val*n+n ≤ addresses.length := by
    rw [show addresses.length = 3*n from List.length_ofFn,← Nat.succ_mul]
    exact Nat.mul_le_mul_right n bin.isLt
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro i hi hi'
    rw [List.getElem_take,List.getElem_drop]
    dsimp only [addresses]
    rw [List.getElem_ofFn,List.getElem_ofFn]
    have hiN : i < n := by simpa only [List.length_ofFn] using hi'
    have hFit : bin.val*n+i < 3*n := by
      have h := hSize
      simp only [addresses,List.length_ofFn] at h
      exact lt_of_lt_of_le (Nat.add_lt_add_left hiN _) h
    change flatTrapPermutation π ⟨bin.val*n+i,_⟩ = trapBinAddress π bin ⟨i,_⟩
    have he : (⟨bin.val*n+i,hFit⟩ : Fin (3*7^v)) = finProdFinEquiv (bin,⟨i,hiN⟩) := by
      apply Fin.ext
      change bin.val*n+i = i+n*bin.val
      ac_rfl
    rw [he]
    simp [flatTrapPermutation,trapBinAddress]

/-- Extract exactly one bin's addresses from the full private permutation
chart used by the verifier throughout authenticated evaluation. -/
theorem trapBinAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (π : Equiv.Perm (Positions v)) (bin : Fin 3),
      f (tup [wireList (List.ofFn (flatTrapPermutation π)),unary (7^v),unary bin.val]) =
        wireList (List.ofFn (trapBinAddress π bin)) := by
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  obtain ⟨mulWidth,hMulWidth,hm⟩ := mul (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let offset (w : Str) := mulWidth (tup [field 2 w,field 1 w])
  have hOffset : PolyTimeComputable offset := hMulWidth.comp ((hField 2).tup2 (hField 1))
  refine ⟨fun w => slice (tup [tup [field 0 w,offset w],field 1 w]),
    hSlice.comp (((hField 0).tup2 hOffset).tup2 (hField 1)),?_⟩
  intro v π bin
  let n := 7^v
  let table := List.ofFn (flatTrapPermutation π)
  let encoded := table.map (fun j => unary j.val)
  let w := tup [wireList table,unary n,unary bin.val]
  have h0 : field 0 w = tup encoded := hF 0 ![wireList table,unary n,unary bin.val]
  have h1 : field 1 w = unary n := hF 1 ![wireList table,unary n,unary bin.val]
  have h2 : field 2 w = unary bin.val := hF 2 ![wireList table,unary n,unary bin.val]
  have hStart : offset w = unary (bin.val*n) := by
    change mulWidth (tup [field 2 w,field 1 w]) = _
    rw [h2,h1]
    exact hm ![bin.val,n]
  have hFit : bin.val*n+n ≤ encoded.length := by
    rw [show encoded.length = 3*n by simp only [encoded,table,List.length_map,List.length_ofFn]; rfl, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right n bin.isLt
  change slice (tup [tup [field 0 w,offset w],field 1 w]) = _
  rw [h0,h1,hStart,hs _ _ _ hFit]
  rw [show encoded = table.map (fun j => unary j.val) from rfl,← List.map_drop,← List.map_take,cvqcPrivate2_trapBinAddress_slice]
  rfl

private def MeasurementBasis.cvqcPrivate2_ordinal : MeasurementBasis → ℕ
  | .z => 0
  | .x => 1

/-- A physical readout request with both original Pauli masks and the
shared permutation chart. -/
def nativeTrapReadoutRequest (v : ℕ) (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (pad : Pad (Positions v)) (raw : Report v) : Str :=
  tup [unary (7^v),unary B.cvqcPrivate2_ordinal,wireList (List.ofFn (flatTrapPermutation π)),wordStr (flatTrapReport raw),
    tup [wordStr (flatTrapReport pad.x),wordStr (flatTrapReport pad.z)]]

/-- Check an original physical report using the complete shared
permutation chart and the original X and Z Pauli masks. -/
theorem nativeTrapReportFromPermutation_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (B : MeasurementBasis) (π : Equiv.Perm (Positions v)) (pad : Pad (Positions v)) (raw : Report v),
      f (nativeTrapReadoutRequest v B π pad raw) = encOptBool (B.decode v π pad raw) := by
  obtain ⟨bins,hBins,hb⟩ := trapBinAddress_polytime
  obtain ⟨decode,hDecode,hd⟩ := nativeTrapReportReadout_polytime
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let table (f : Str → Str) (w : Str) := bins (tup [field 2 w,field 0 w,f w])
  have hTable {f : Str → Str} (hf : PolyTimeComputable f) : PolyTimeComputable (table f) := by
    apply hBins.comp
    apply tuple_polytime [field 2,field 0,f]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 2
    · exact hField 0
    · exact hf
  let traps := table (inc ∘ field 1)
  have hTraps : PolyTimeComputable traps := hTable (hInc.comp (hField 1))
  let mask (w : Str) := pick (tup [field 1 w,field 4 w])
  have hMask : PolyTimeComputable mask := hPick.comp ((hField 1).tup2 (hField 4))
  let args (w : Str) := tup [field 0 w,table zero w,traps w,field 3 w,mask w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,table zero,traps,field 3,mask]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hTable hZero
    · exact hTraps
    · exact hField 3
    · exact hMask
  refine ⟨decode ∘ args,hDecode.comp hArgs,?_⟩
  intro v B π pad raw
  let n := 7^v
  let whole := wireList (List.ofFn (flatTrapPermutation π))
  let reports := wordStr (flatTrapReport raw)
  let masks := [wordStr (flatTrapReport pad.x),wordStr (flatTrapReport pad.z)]
  let a : Fin 5 → Str := ![unary n,unary B.cvqcPrivate2_ordinal,whole,reports,tup masks]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hWidth : field 0 w = unary n := hA 0
  have hWord : field 2 w = whole := hA 2
  have hBasis : field 1 w = unary B.cvqcPrivate2_ordinal := hA 1
  have hZeroEq : zero w = unary 0 := by
    have he : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [zero,StringTransducers.rewriteBits,he,List.append_nil]
    rfl
  have hData : table zero w = wireList (List.ofFn (trapBinAddress π 0)) := by
    change bins (tup [field 2 w,field 0 w,zero w]) = _
    rw [hWord,hWidth,hZeroEq]
    exact hb v π 0
  have hTrapEq : traps w = wireList (List.ofFn (trapBinAddress π B.trapSlot)) := by
    change bins (tup [field 2 w,field 0 w,inc (field 1 w)]) = _
    have hi : inc (field 1 w) = unary B.trapSlot.val := by
      rw [hBasis]
      cases B <;> rfl
    rw [hWord,hWidth,hi]
    exact hb v π B.trapSlot
  have hMaskEq : mask w = wordStr (flatTrapReport (B.flipMask pad)) := by
    change pick (tup [field 1 w,field 4 w]) = _
    rw [hBasis,show field 4 w = tup masks from hA 4,hk _ _ (by cases B <;> simp [masks,MeasurementBasis.cvqcPrivate2_ordinal])]
    cases B <;> rfl
  change decode (tup [field 0 w,table zero w,traps w,field 3 w,mask w]) = _
  rw [hWidth,hData,hTrapEq,show field 3 w = reports from hA 3,hMaskEq]
  exact hd v B π pad raw

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePauliDepolarization


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePauliTag
open scoped Matrix

private def cvqcPrivate3_flipMatrix {m : ℕ} (i : Fin m) : Matrix (Qubits m) (Qubits m) ℂ :=
  Matrix.of fun x y => if flipAt i x = y then 1 else 0

private theorem cvqcPrivate3_bitFlip_matrix {m : ℕ} (i : Fin m) :
    (nativeCircuitLinear (bitFlipWord i)).toMatrix' = cvqcPrivate3_flipMatrix i := by
  apply Matrix.mulVec_injective
  funext v
  rw [show (nativeCircuitLinear (bitFlipWord i)).toMatrix' *ᵥ v = runLayered (bitFlipWord i) v
    from wordOperator_mulVec _ _, run_bitFlipWord]
  funext x
  simp [Matrix.mulVec, dotProduct, cvqcPrivate3_flipMatrix, bitFlip, ite_mul]

private theorem cvqcPrivate3_bitPhase_matrix {m : ℕ} (i : Fin m) :
    (nativeCircuitLinear (bitPhaseWord i)).toMatrix' =
      Matrix.diagonal (fun x : Qubits m => answerSign (x i)) := by
  apply Matrix.mulVec_injective
  funext v
  rw [show (nativeCircuitLinear (bitPhaseWord i)).toMatrix' *ᵥ v = runLayered (bitPhaseWord i) v
    from wordOperator_mulVec _ _, run_bitPhaseWord]
  funext x
  rw [Matrix.mulVec_diagonal]
  rfl

theorem nativeBitFlipChannel_apply {m : ℕ} (i : Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ)
    (x y : Qubits m) :
    nativeWordChannel (bitFlipWord i) ρ x y = ρ (flipAt i x) (flipAt i y) := by
  change ((nativeCircuitLinear (bitFlipWord i)).toMatrix' * ρ *
    ((nativeCircuitLinear (bitFlipWord i)).toMatrix')ᴴ) x y = _
  rw [cvqcPrivate3_bitFlip_matrix]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cvqcPrivate3_flipMatrix, mul_ite]

theorem nativeBitPhaseChannel_apply {m : ℕ} (i : Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ)
    (x y : Qubits m) :
    nativeWordChannel (bitPhaseWord i) ρ x y = answerSign (x i) * answerSign (y i) * ρ x y := by
  change ((nativeCircuitLinear (bitPhaseWord i)).toMatrix' * ρ *
    ((nativeCircuitLinear (bitPhaseWord i)).toMatrix')ᴴ) x y = _
  rw [cvqcPrivate3_bitPhase_matrix]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  cases hx : x i <;> cases hy : y i <;> simp [answerSign, hy, Pi.star_apply]

/-- Average applying a native Pauli word with applying the identity. -/
noncomputable def fairNativeWord {m : ℕ} (c : Layered m) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] Matrix (Qubits m) (Qubits m) ℂ :=
  (1 / 2 : ℝ) • (LinearMap.id + nativeWordChannel c)

theorem fairNativeWord_apply {m : ℕ} (c : Layered m) (ρ : Matrix (Qubits m) (Qubits m) ℂ)
    (x y : Qubits m) :
    fairNativeWord c ρ x y = (1 / 2 : ℂ) * (ρ x y + nativeWordChannel c ρ x y) := by
  simp [fairNativeWord, Matrix.smul_apply, Complex.real_smul, Matrix.add_apply, mul_add]

/-- The native Z average erases exactly the off-diagonal blocks of its wire. -/
theorem nativeBitDephase_apply {m : ℕ} (i : Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ) (x y : Qubits m) :
    fairNativeWord (bitPhaseWord i) ρ x y = if x i = y i then ρ x y else 0 := by
  rw [fairNativeWord_apply, nativeBitPhaseChannel_apply]
  cases x i <;> cases y i <;> simp [answerSign] <;> ring

/-- Two native Pauli averages replace the chosen wire with the uniform bit,
retaining all other density entries and correlations with the spectator wires. -/
theorem nativeBitDepolarize_apply {m : ℕ} (i : Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ)
    (x y : Qubits m) :
    fairNativeWord (bitFlipWord i) (fairNativeWord (bitPhaseWord i) ρ) x y =
      if x i = y i then (1 / 2 : ℂ) * (∑ b : Bool, ρ (Function.update x i b) (Function.update y i b)) else 0 := by
  rw [fairNativeWord_apply, nativeBitFlipChannel_apply, nativeBitDephase_apply, nativeBitDephase_apply]
  simp only [flipAt_apply_eq]
  have hx := Function.update_eq_self i x
  have hy := Function.update_eq_self i y
  cases ex : x i <;> cases ey : y i
  all_goals
    rw [ex] at hx
    rw [ey] at hy
    simp [flipAt, ex, ey, hx, hy, add_comm]

/-- Uniform replacement of the selected data register. The outside register is
left in the partial trace of the input, with its entire matrix retained. -/
noncomputable def uniformOnWires {k m : ℕ} (e : Fin k ↪ Fin m)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) : Matrix (Qubits m) (Qubits m) ℂ := by
  classical
  exact Matrix.of fun x y => if x ∘ e = y ∘ e then (1 / 2 : ℂ) ^ k *
    ∑ r : Qubits k, ρ (Steane.replaceBits e x r) (Steane.replaceBits e y r) else 0

private theorem cvqcPrivate3_replaceBits_snoc {k m : ℕ} (e : Fin k ↪ Fin m) (i : Fin m) (hi : i ∉ Set.range e)
    (x : Qubits m) (r : Qubits k) (bit : Bool) :
    Steane.replaceBits (Fin.Embedding.snoc e hi) x (Fin.snoc r bit) =
      Function.update (Steane.replaceBits e x r) i bit := by
  funext j
  by_cases hij : j = i
  · subst j
    rw [Function.update_self]
    let f := Fin.Embedding.snoc e hi
    let rb : Qubits (k + 1) := Fin.snoc r bit
    have hFin : f (Fin.last k) = i := Fin.Embedding.snoc_last
    have hPoint : Steane.replaceBits f x rb (f (Fin.last k)) = rb (Fin.last k) :=
      Steane.replaceBits_inside f x rb (Fin.last k)
    exact ((congrArg (Steane.replaceBits f x rb) hFin.symm).trans hPoint).trans (by simp [rb])
  · rw [Function.update_of_ne hij]
    by_cases he : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := he
      have h : Steane.replaceBits (Fin.Embedding.snoc e hi) x (Fin.snoc r bit) (e a) = r a := by
        rw [← Fin.Embedding.snoc_castSucc (ha := hi) (i := a), Steane.replaceBits_inside, Fin.snoc_castSucc]
      rw [h, Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside e _ _ _ he]
      apply Steane.replaceBits_outside
      rintro ⟨a, ha⟩
      revert ha
      refine Fin.lastCases ?_ (fun b => ?_) a
      · rw [Fin.Embedding.snoc_last]
        exact fun h => hij h.symm
      · rw [Fin.Embedding.snoc_castSucc]
        exact fun h => he ⟨b, h⟩

private theorem cvqcPrivate3_restrict_snoc_eq {k m : ℕ} (e : Fin k ↪ Fin m) (i : Fin m) (hi : i ∉ Set.range e)
    (x y : Qubits m) :
    (x ∘ Fin.Embedding.snoc e hi = y ∘ Fin.Embedding.snoc e hi) ↔
      (x ∘ e = y ∘ e ∧ x i = y i) := by
  constructor
  · intro h
    constructor
    · funext a
      simpa only [Function.comp_apply, Fin.Embedding.snoc_castSucc] using congrFun h a.castSucc
    · simpa only [Function.comp_apply, Fin.Embedding.snoc_last] using congrFun h (Fin.last k)
  · rintro ⟨h, hLast⟩
    funext a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simpa only [Function.comp_apply, Fin.Embedding.snoc_last] using hLast
    · simpa only [Function.comp_apply, Fin.Embedding.snoc_castSucc] using congrFun h b

private theorem cvqcPrivate3_uniformOnWires_empty {m : ℕ} (e : Fin 0 ↪ Fin m) (ρ : Matrix (Qubits m) (Qubits m) ℂ) :
    uniformOnWires e ρ = ρ := by
  classical
  ext x y
  have hXY : x ∘ e = y ∘ e := Subsingleton.elim _ _
  let t : Qubits 0 := fun i => i.elim0
  have hSum : (Finset.univ : Finset (Qubits 0)) = {t} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim i t
  have hr (z : Qubits m) : Steane.replaceBits e z t = z := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, _⟩ => i.elim0)
  simp only [uniformOnWires, Matrix.of_apply, if_pos hXY, pow_zero, one_mul,
    hSum, Finset.sum_singleton, hr]

private theorem cvqcPrivate3_uniformOnWires_snoc {k m : ℕ} (e : Fin k ↪ Fin m) (i : Fin m) (hi : i ∉ Set.range e)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) :
    uniformOnWires (Fin.Embedding.snoc e hi) ρ =
      uniformOnWires e (fairNativeWord (bitFlipWord i) (fairNativeWord (bitPhaseWord i) ρ)) := by
  classical
  ext x y
  simp only [uniformOnWires, Matrix.of_apply, cvqcPrivate3_restrict_snoc_eq]
  by_cases hxy : x ∘ e = y ∘ e
  · by_cases hSite : x i = y i
    · have hTerm (r : Qubits k) :
          (fairNativeWord (bitFlipWord i)) ((fairNativeWord (bitPhaseWord i)) ρ)
            (Steane.replaceBits e x r) (Steane.replaceBits e y r) =
          (1 / 2 : ℂ) * (∑ b : Bool, ρ
            (Steane.replaceBits (Fin.Embedding.snoc e hi) x (Fin.snoc r b))
            (Steane.replaceBits (Fin.Embedding.snoc e hi) y (Fin.snoc r b))) := by
        rw [nativeBitDepolarize_apply, Steane.replaceBits_outside e _ _ _ hi,
          Steane.replaceBits_outside e _ _ _ hi, if_pos hSite]
        simp only [cvqcPrivate3_replaceBits_snoc]
      simp only [hxy, hSite, and_self, if_true, hTerm]
      rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ]
      apply congrArg (fun z => ((1 / 2 : ℂ) ^ (k + 1)) * z)
      let g (t : Qubits (k + 1)) := ρ (Steane.replaceBits (Fin.Embedding.snoc e hi) x t)
        (Steane.replaceBits (Fin.Embedding.snoc e hi) y t)
      let f (p : Bool × Qubits k) := g (Fin.snoc p.2 p.1)
      calc
        _ = ∑ p : Bool × Qubits k, f p :=
          (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)) f g (fun _ => rfl)).symm
        _ = _ := (Fintype.sum_prod_type f).trans Finset.sum_comm
    · have hTerm (r : Qubits k) :
          (fairNativeWord (bitFlipWord i)) ((fairNativeWord (bitPhaseWord i)) ρ)
            (Steane.replaceBits e x r) (Steane.replaceBits e y r) = 0 := by
        rw [nativeBitDepolarize_apply, Steane.replaceBits_outside e _ _ _ hi,
          Steane.replaceBits_outside e _ _ _ hi, if_neg hSite]
      simp [hxy, hSite, hTerm]
  · simp [hxy]

/-- Data-wire embedding shared by the retained state and all native source
continuations. -/
def retainedDataEmbedding (n : ℕ) : Fin 9 ↪ Fin (regularTagWidth n) where
  toFun := retainedDataWire n
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change i.val + 1 + 1 = j.val + 1 + 1 at he
    omega

private def cvqcPrivate3_dataPrefixEmbedding (n : ℕ) {k : ℕ} (hk : k ≤ 9) : Fin k ↪ Fin (regularTagWidth n) :=
  (Fin.castLEEmb hk).trans (retainedDataEmbedding n)

private theorem cvqcPrivate3_prefixWire_snoc {n k : ℕ} (hk : k + 1 ≤ 9) :
    let e := cvqcPrivate3_dataPrefixEmbedding n (Nat.le_of_succ_le hk)
    let i := retainedDataWire n ⟨k, hk⟩
    ∃ h : i ∉ Set.range e, cvqcPrivate3_dataPrefixEmbedding n hk = Fin.Embedding.snoc e h := by
  dsimp only
  have h : retainedDataWire n (⟨k, hk⟩ : Fin 9) ∉
      Set.range (cvqcPrivate3_dataPrefixEmbedding n (Nat.le_of_succ_le hk)) := by
    rintro ⟨j, hj⟩
    change retainedDataEmbedding n (Fin.castLE (Nat.le_of_succ_le hk) j) =
      retainedDataEmbedding n ⟨k, hk⟩ at hj
    have he := congrArg Fin.val ((retainedDataEmbedding n).injective hj)
    change j.val = k at he
    omega
  refine ⟨h, ?_⟩
  apply Function.Embedding.ext
  intro j
  refine Fin.lastCases ?_ (fun a => ?_) j
  · rw [Fin.Embedding.snoc_last]
    rfl
  · rw [Fin.Embedding.snoc_castSucc]
    rfl

private theorem cvqcPrivate3_nativeGenerator_even {n k : ℕ} (hk : k < 9) :
    nativeTwirlGenerator n (2 * k) = nativeWordChannel (bitFlipWord (retainedDataWire n ⟨k, hk⟩)) := by
  have h : 2 * k < 19 := by omega
  change nativeWordChannel (if h : 2 * k < 19 then nativeSourceTwirlWord n ⟨2 * k, h⟩ else []) = _
  rw [dif_pos h]
  unfold nativeSourceTwirlWord
  simp only [show 2 * k < 18 by omega, dif_pos, show 2 * k % 2 = 0 by omega, if_true]
  congr
  omega

private theorem cvqcPrivate3_nativeGenerator_odd {n k : ℕ} (hk : k < 9) :
    nativeTwirlGenerator n (2 * k + 1) = nativeWordChannel (bitPhaseWord (retainedDataWire n ⟨k, hk⟩)) := by
  have h : 2 * k + 1 < 19 := by omega
  change nativeWordChannel (if h : 2 * k + 1 < 19 then nativeSourceTwirlWord n ⟨2 * k + 1, h⟩ else []) = _
  rw [dif_pos h]
  unfold nativeSourceTwirlWord
  simp only [show 2 * k + 1 < 18 by omega, dif_pos, show (2 * k + 1) % 2 ≠ 0 by omega, if_false]
  congr
  omega

private theorem cvqcPrivate3_nativeSourceTwirlPrefix_data {n k : ℕ} (hk : k ≤ 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    sourceTwirlPrefix (nativeTwirlGenerator n) (2 * k) ρ = uniformOnWires (cvqcPrivate3_dataPrefixEmbedding n hk) ρ := by
  induction k generalizing ρ with
  | zero => exact (cvqcPrivate3_uniformOnWires_empty _ _).symm
  | succ k ih =>
    have hk' : k ≤ 9 := Nat.le_of_succ_le hk
    have hh : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hh]
    simp only [sourceTwirlPrefix, LinearMap.comp_apply, cvqcPrivate3_nativeGenerator_even hk, cvqcPrivate3_nativeGenerator_odd hk]
    change sourceTwirlPrefix (nativeTwirlGenerator n) (2 * k)
      (fairNativeWord (bitFlipWord (retainedDataWire n ⟨k, hk⟩))
        (fairNativeWord (bitPhaseWord (retainedDataWire n ⟨k, hk⟩)) ρ)) = _
    rw [ih hk']
    obtain ⟨h, he⟩ := cvqcPrivate3_prefixWire_snoc (n := n) hk
    rw [he, cvqcPrivate3_uniformOnWires_snoc]

/-- The full native eighteen-stage source twirl is literally uniform replacement
of the nine data wires, with all residual and flag matrix entries retained. -/
theorem nativeFullTwirl_uniformData {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ = uniformOnWires (retainedDataEmbedding n) ρ := by
  have h := cvqcPrivate3_nativeSourceTwirlPrefix_data (n := n) (k := 9) le_rfl ρ
  have hE : cvqcPrivate3_dataPrefixEmbedding n (le_rfl : 9 ≤ 9) = retainedDataEmbedding n := by
    apply Function.Embedding.ext
    intro i
    rfl
  simpa only [hE] using h

/-- The physical flag average erases only its off-diagonal blocks, after
uniformly replacing the nine data wires. -/
theorem nativeFullTwirl_uniformData_dephasedFlag {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) (x y : Qubits (regularTagWidth n)) :
    fairNativeWord (bitPhaseWord (retainedFlagWire n)) (sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ) x y =
      if x (retainedFlagWire n) = y (retainedFlagWire n)
      then uniformOnWires (retainedDataEmbedding n) ρ x y else 0 := by
  rw [nativeBitDephase_apply, nativeFullTwirl_uniformData]


end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPauliHistory


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7100

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

/-- Rewriting the output basis by an equivalence preserves the carried
ciphertext trace mass. -/
theorem nativePacket_refMass_reindex_rows {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (K : Matrix B A ℂ) (Ω : Matrix A A ℂ) (e : C ≃ B) : refMass Ω (K.submatrix e id) = refMass Ω K := by
  unfold refMass
  have h : K.submatrix e id * Ω * (K.submatrix e id)ᴴ = (K * Ω * Kᴴ).submatrix e e := by
    symm
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
  rw [h]
  congr 1
  exact e.sum_comp (fun p => (K * Ω * Kᴴ) p p)

/-- The ciphertext reference for a consumed arbitrary-width packet and
its surviving plaintext chart. -/
noncomputable def nativePacketInitialReference {C D : Type*} {width : ℕ}
    (plain : NativeMeasuredWord width × C ≃ D) (Ω : Matrix C C ℂ) : Matrix D D ℂ :=
  ((((Fintype.card (NativeMeasuredWord width) : ℂ)⁻¹) • (1 : Matrix (NativeMeasuredWord width) (NativeMeasuredWord width) ℂ)) ⊗ₖ Ω).submatrix
    plain.symm plain.symm

/-- One actual packet Pauli step retaining the native prover basis and
using the original plaintext chart to identify the consumed coordinates. -/
noncomputable def nativePacketPauliPhysicalRawBranch {n width : ℕ} {A C D : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (physical : NativeMeasuredWord width × A ≃ Qubits n) (plain : NativeMeasuredWord width × C ≃ D)
    (K : Matrix (Qubits n) D ℂ)
    (raw : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    Matrix (Qubits n) C ℂ :=
  nativePacketPauliCarriedRawBranch s select msg physical (K.submatrix physical plain) raw q

/-- The Pauli coefficients of the actual raw reply retain exactly the
previous reference, even when the physical and plaintext charts differ. -/
theorem nativePacketPauliPhysicalRawBranch_reference {n width : ℕ} {A C D : Type*}
    [Fintype A] [Fintype C] [Fintype D] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (physical : NativeMeasuredWord width × A ≃ Qubits n) (plain : NativeMeasuredWord width × C ≃ D)
    (K : Matrix (Qubits n) D ℂ) (Ω : Matrix C C ℂ) :
    (∑ raw : Qubits s.outW.length, ∑ q : NativeMeasuredWord width × NativeMeasuredWord width,
      refMass Ω (nativePacketPauliPhysicalRawBranch s select msg physical plain K raw q)) =
    refMass (nativePacketInitialReference plain Ω) K := by
  unfold nativePacketPauliPhysicalRawBranch
  rw [nativePacketPauliCarriedRawBranch_reference]
  let Ω₀ := (((Fintype.card (NativeMeasuredWord width) : ℂ)⁻¹) • (1 : Matrix (NativeMeasuredWord width) (NativeMeasuredWord width) ℂ)) ⊗ₖ Ω
  change refMass Ω₀ ((K.submatrix id plain).submatrix physical id) = _
  rw [nativePacket_refMass_reindex_rows,refMass_reindex_columns]
  rfl

/-- Each original round can consume a different width, retaining its
exact original reply and an internal Pauli label of that width. -/
abbrev NativePacketPauliHistory {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n) : ℕ → Type
  | 0 => Unit
  | k+1 => NativePacketPauliHistory width step k ×
    (Qubits (step k).outW.length × (NativeMeasuredWord (width k) × NativeMeasuredWord (width k)))

noncomputable instance nativePacketPauliHistoryFintype {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n) :
    (k : ℕ) → Fintype (NativePacketPauliHistory width step k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd (NativePacketPauliHistory width step k)
      (Qubits (step k).outW.length × (NativeMeasuredWord (width k) × NativeMeasuredWord (width k)))
      (nativePacketPauliHistoryFintype width step k) inferInstance

/-- Read the same complete native history as an indexed tape. The
widths of raw replies and Pauli labels follow the original clock. -/
def nativePacketPauliHistoryTapeEquiv {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n) :
    (k : ℕ) → NativePacketPauliHistory width step k ≃
      (∀ i : Fin k, Qubits (step i.val).outW.length × (NativeMeasuredWord (width i.val) × NativeMeasuredWord (width i.val)))
  | 0 => { toFun := fun _ i => Fin.elim0 i
           invFun := fun _ => ()
           left_inv := fun _ => rfl
           right_inv := fun _ => funext (fun i => Fin.elim0 i) }
  | k+1 =>
    let A := fun i : Fin (k+1) => Qubits (step i.val).outW.length ×
      (NativeMeasuredWord (width i.val) × NativeMeasuredWord (width i.val))
    ((nativePacketPauliHistoryTapeEquiv width step k).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodComm (∀ i : Fin k, A i.castSucc) (A (Fin.last k))).trans (Fin.snocEquiv A))

theorem nativePacketPauliHistoryTapeEquiv_prefix {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (k : ℕ) (prev : NativePacketPauliHistory width step k) (raw : Qubits (step k).outW.length)
    (q : NativeMeasuredWord (width k) × NativeMeasuredWord (width k)) (i : Fin k) :
    nativePacketPauliHistoryTapeEquiv width step (k+1) (prev,raw,q) i.castSucc =
      nativePacketPauliHistoryTapeEquiv width step k prev i := by
  change Fin.snoc (α := fun j : Fin (k+1) => Qubits (step j.val).outW.length ×
    (NativeMeasuredWord (width j.val) × NativeMeasuredWord (width j.val)))
    (nativePacketPauliHistoryTapeEquiv width step k prev) (raw,q) i.castSucc = _
  exact Fin.snoc_castSucc _ _ _

theorem nativePacketPauliHistoryTapeEquiv_last {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (k : ℕ) (prev : NativePacketPauliHistory width step k) (raw : Qubits (step k).outW.length)
    (q : NativeMeasuredWord (width k) × NativeMeasuredWord (width k)) :
    nativePacketPauliHistoryTapeEquiv width step (k+1) (prev,raw,q) (Fin.last k) = (raw,q) := by
  change Fin.snoc (α := fun j : Fin (k+1) => Qubits (step j.val).outW.length ×
    (NativeMeasuredWord (width j.val) × NativeMeasuredWord (width j.val)))
    (nativePacketPauliHistoryTapeEquiv width step k prev) (raw,q) (Fin.last k) = _
  exact Fin.snoc_last _ _

/-- The nested native history formed by the rows in their original order. -/
def nativePacketPauliHistoryFromRows {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (raw : ∀ k, Qubits (step k).outW.length) (q : ∀ k, NativeMeasuredWord (width k) × NativeMeasuredWord (width k)) :
    (k : ℕ) → NativePacketPauliHistory width step k
  | 0 => ()
  | k+1 => (nativePacketPauliHistoryFromRows width step raw q k,raw k,q k)

theorem nativePacketPauliHistoryTapeEquiv_fromRows {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (raw : ∀ k, Qubits (step k).outW.length) (q : ∀ k, NativeMeasuredWord (width k) × NativeMeasuredWord (width k))
    (k : ℕ) (i : Fin k) :
    nativePacketPauliHistoryTapeEquiv width step k (nativePacketPauliHistoryFromRows width step raw q k) i =
      (raw i.val,q i.val) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [nativePacketPauliHistoryFromRows]
    apply Fin.lastCases (motive := fun i => nativePacketPauliHistoryTapeEquiv width step (k+1)
      (nativePacketPauliHistoryFromRows width step raw q k,raw k,q k) i = (raw i.val,q i.val)) _ _ i
    · exact nativePacketPauliHistoryTapeEquiv_last width step k _ _ _
    · intro i'
      exact (nativePacketPauliHistoryTapeEquiv_prefix width step k _ _ _ i').trans (ih i')

/-- Follow the original adaptive classical policy on complete raw
reports. The internal Pauli label is never part of the transcript. -/
def nativePacketPauliTranscript {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) :
    (k : ℕ) → NativePacketPauliHistory width step k → Transcript
  | 0, _ => initial
  | k+1, (old,raw,_q) =>
    let tr := nativePacketPauliTranscript width step next initial k old
    tr ++ [(next tr,List.ofFn raw)]

/-- The adaptive verifier history determined by the literal raw reply
tape. The analytical Pauli labels never enter the transcript. -/
def nativePacketTranscriptFromRows {n : ℕ} (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (raw : ∀ k, Qubits (step k).outW.length) : ℕ → Transcript
  | 0 => initial
  | k+1 =>
    let tr := nativePacketTranscriptFromRows step next initial raw k
    tr ++ [(next tr,List.ofFn (raw k))]

theorem nativePacketTranscriptFromRows_length {n : ℕ} (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (raw : ∀ k, Qubits (step k).outW.length) (k : ℕ) :
    (nativePacketTranscriptFromRows step next initial raw k).length = initial.length+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nativePacketTranscriptFromRows,List.length_append,ih,List.length_singleton,Nat.add_assoc]

/-- The snoc history and its chronological raw table replay the same
original verifier messages. -/
theorem nativePacketTranscriptFromRows_foldl {n : ℕ} (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (raw : ∀ k, Qubits (step k).outW.length) (k : ℕ) :
    nativePacketTranscriptFromRows step next initial raw k =
      (List.ofFn (fun i : Fin k => List.ofFn (raw i.val))).foldl (fun tr r => tr ++ [(next tr,r)]) initial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nativePacketTranscriptFromRows,ih,List.ofFn_succ_last,List.foldl_append]
    rfl

theorem nativePacketTranscriptFromRows_take {n : ℕ} (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (raw : ∀ k, Qubits (step k).outW.length)
    (k h : ℕ) (hk : k ≤ h) :
    (nativePacketTranscriptFromRows step next initial raw h).take (initial.length+k) =
      nativePacketTranscriptFromRows step next initial raw k := by
  induction h with
  | zero =>
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simp only [nativePacketTranscriptFromRows,Nat.add_zero,List.take_length]
  | succ h ih =>
    by_cases he : k = h+1
    · subst k
      rw [← nativePacketTranscriptFromRows_length step next initial raw (h+1),List.take_length]
    · rw [nativePacketTranscriptFromRows,List.take_append_of_le_length,ih (by omega)]
      rw [nativePacketTranscriptFromRows_length]
      exact Nat.add_le_add_left (by omega) _

theorem nativePacketPauliTranscript_fromRows {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (raw : ∀ k, Qubits (step k).outW.length)
    (q : ∀ k, NativeMeasuredWord (width k) × NativeMeasuredWord (width k)) (k : ℕ) :
    nativePacketPauliTranscript width step next initial k (nativePacketPauliHistoryFromRows width step raw q k) =
      nativePacketTranscriptFromRows step next initial raw k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nativePacketPauliHistoryFromRows,nativePacketPauliTranscript,nativePacketTranscriptFromRows,ih]

/-- Replay the sequence of literal arbitrary-prover Pauli coefficients in
chronological order, carrying the whole native ciphertext operator. -/
noncomputable def nativePacketPauliHistoryOperator {n : ℕ} {A C : ℕ → Type} [∀ k, Fintype (A k)]
    (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (width k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (width k) × A k ≃ Qubits n)
    (plain : ∀ k, NativeMeasuredWord (width k) × C (k+1) ≃ C k)
    (K : Matrix (Qubits n) (C 0) ℂ) :
    (k : ℕ) → NativePacketPauliHistory width step k → Matrix (Qubits n) (C k) ℂ
  | 0, _ => K
  | k+1, (old,raw,q) =>
    let tr := nativePacketPauliTranscript width step next initial k old
    nativePacketPauliPhysicalRawBranch (step k) (select k tr) (next tr) (physical k tr) (plain k)
      (nativePacketPauliHistoryOperator width step select next initial physical plain K k old) raw q

/-- The exact variable-width adaptive transcript and its Pauli
refinements preserve the original reference budget at every prefix. -/
theorem nativePacketPauliHistory_reference {n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (width k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (width k) × A k ≃ Qubits n)
    (plain : ∀ k, NativeMeasuredWord (width k) × C (k+1) ≃ C k)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hΩ : ∀ k, Ω k = nativePacketInitialReference (plain k) (Ω (k+1))) (rounds : ℕ) :
    (∑ path : NativePacketPauliHistory width step rounds, refMass (Ω rounds)
      (nativePacketPauliHistoryOperator width step select next initial physical plain K rounds path)) =
    refMass (Ω 0) K := by
  induction rounds with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) K) = _
    simp
  | succ k ih =>
    rw [← ih]
    change (∑ path : NativePacketPauliHistory width step k ×
         (Qubits (step k).outW.length × (NativeMeasuredWord (width k) × NativeMeasuredWord (width k))),
        refMass (Ω (k+1)) (nativePacketPauliHistoryOperator width step select next initial physical plain K (k+1) path)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro prev _
    rw [Fintype.sum_prod_type]
    let T := nativePacketPauliTranscript width step next initial k prev
    let prior := nativePacketPauliHistoryOperator width step select next initial physical plain K k prev
    rw [hΩ k]
    exact nativePacketPauliPhysicalRawBranch_reference (step k) (select k T) (next T) (physical k T) (plain k) prior (Ω (k+1))

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPauliTwirl


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

/-- The original consumed Pauli pad as a matrix on a complete measured
packet and an arbitrary carried system. -/
noncomputable def nativePacketInputPad {width : ℕ} {C : Type*}
    (pad : NativeMeasuredWord width × NativeMeasuredWord width) :
    Matrix (NativeMeasuredWord width × C) (NativeMeasuredWord width × C) ℂ :=
  Matrix.of fun p z => if z = (p.1+pad.1,p.2) then PauliBinary.sign (pad.2 ⬝ᵥ (p.1+pad.1)) else 0

theorem nativePacketInputPad_mulVec {width : ℕ} {C : Type*} [Fintype C]
    (pad : NativeMeasuredWord width × NativeMeasuredWord width) (u : NativeMeasuredWord width × C → ℂ) :
    nativePacketInputPad pad *ᵥ u = nativePacketIncomingMaskedVector pad u := by
  funext z
  simp only [nativePacketInputPad,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,nativePacketIncomingMaskedVector]

/-- The actual compensated native response on the original ciphertext
input. The native measured-word selector is an explicit row condition,
while the underlying Kraus operator uses the entire original raw word. -/
theorem nativePacketRetainedPad_operator {n width : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord width × A) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (decoded : NativeMeasuredWord width)
    (pad : NativeMeasuredWord width × NativeMeasuredWord width) :
    retainedPaddedBranch (nativePacketRawRound s select msg chart raw * K) decoded pad =
      if decoded+pad.1 = select raw then
        answerOperator s msg raw * K.submatrix chart.symm id * nativePacketInputPad pad else 0 := by
  apply Matrix.mulVec_injective
  funext u x
  rw [retainedPaddedBranch_nativePacketMaskedVector,← Matrix.mulVec_mulVec,nativePacketRawRound_mulVec]
  let P : Matrix (NativeMeasuredWord width × C) (NativeMeasuredWord width × C) ℂ := nativePacketInputPad pad
  let B : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ := K.submatrix chart.symm id
  let t : NativeMeasuredWord width × C → ℂ := u
  by_cases h : decoded+pad.1 = select raw
  · simp only [if_pos h]
    change rawResponse (some s) msg (List.ofFn raw) ((K *ᵥ nativePacketIncomingMaskedVector pad t) ∘ chart.symm) x =
      ((answerOperator s msg raw * B * P) *ᵥ t) x
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,show P *ᵥ t = _ from nativePacketInputPad_mulVec pad t]
    have hBasis :
        (K *ᵥ nativePacketIncomingMaskedVector pad t) ∘ chart.symm =
          B *ᵥ nativePacketIncomingMaskedVector pad t := rfl
    rw [hBasis]
    exact congrFun ((rawResponse_reply (some s) msg raw _).trans (answerOperator_apply s msg raw _).symm) x
  · simp only [if_neg h,Matrix.zero_mulVec,Pi.zero_apply]

/-- The original raw-row density and pad-dependent hidden report are
partitioned by the fixed verifier acceptance fiber. Only the original
consumed pad is averaged. The ciphertext continuation can still use the
entire raw report and its arbitrary quantum reference. -/
theorem nativePacketRawRound_originalPad_twirl {n width : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord width × A) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (accept : Finset (NativeMeasuredWord width))
    (τ : Matrix (NativeMeasuredWord width × C) (NativeMeasuredWord width × C) ℂ) :
    let W := NativeMeasuredWord width
    let M := nativePacketRawRound s select msg chart raw * K
    let actual := answerOperator s msg raw * K.submatrix chart.symm id
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if select raw+pad.1 ∈ accept then
        let U : Matrix (Qubits n) (W × C) ℂ := actual * nativePacketInputPad pad
        U * τ * Uᴴ
      else 0) =
    ∑ q : W × W, ∑ y ∈ accept,
      let R := retainedDecodedPauliBranch (measuredPauliCoeff M) y q
      R * τ * Rᴴ := by
  intro W M actual
  have hTwirl := retainedReport_postselected_twirl M τ accept
  calc
    _ = (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W, ∑ y ∈ accept,
      retainedPaddedBranch M y pad * τ * (retainedPaddedBranch M y pad)ᴴ) := by
      apply congrArg (_ • ·)
      apply Finset.sum_congr rfl
      intro pad _
      let V : Matrix (Qubits n) (W × C) ℂ := actual * nativePacketInputPad pad
      have hAt (y : W) :
          retainedPaddedBranch M y pad * τ * (retainedPaddedBranch M y pad)ᴴ =
            if y = select raw+pad.1 then V * τ * Vᴴ else 0 := by
        have he : y+pad.1 = select raw ↔ y = select raw+pad.1 := by
          constructor
          · intro h
            rw [← h]
            funext i
            exact ((by decide : ∀ a b : ZMod 2, (a+b)+b = a) (y i) (pad.1 i)).symm
          · rintro rfl
            funext i
            exact (by decide : ∀ a b : ZMod 2, (a+b)+b = a) (select raw i) (pad.1 i)
        rw [nativePacketRetainedPad_operator s select msg chart K raw y pad]
        by_cases h : y = select raw+pad.1
        · simp only [if_pos h,if_pos (he.mpr h),actual,V]
        · simp only [if_neg h,if_neg (he.not.mpr h),Matrix.zero_mul]
      simp only [hAt,Finset.sum_ite_eq',V]
    _ = _ := hTwirl

/-- A Pauli-refined raw reply factors as its ciphertext coefficient
applied to the exact translated plaintext row. The Z character is a
global phase and is retained in this vector identity. -/
theorem nativePacketDecodedPauliBranch_apply {width : ℕ} {C B : Type*} [Fintype C]
    (F : (NativeMeasuredWord width × NativeMeasuredWord width) → Matrix B C ℂ)
    (decoded : NativeMeasuredWord width) (q : NativeMeasuredWord width × NativeMeasuredWord width)
    (ψ : NativeMeasuredWord width × C → ℂ) :
    retainedDecodedPauliBranch F decoded q *ᵥ ψ =
      PauliBinary.sign (q.2 ⬝ᵥ (decoded+q.1)) • (F q *ᵥ fun c => ψ (decoded+q.1,c)) := by
  funext b
  simp only [retainedDecodedPauliBranch,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul]
  rw [Fintype.sum_prod_type]
  let w := decoded+q.1
  change (∑ x : NativeMeasuredWord width, ∑ c : C,
      (if x = w then PauliBinary.sign (q.2 ⬝ᵥ x) * F q b c else 0) * ψ (x,c)) = _
  have hTerm (x : NativeMeasuredWord width) :
      (∑ c : C, (if x = w then PauliBinary.sign (q.2 ⬝ᵥ x) * F q b c else 0) * ψ (x,c)) =
        if x = w then PauliBinary.sign (q.2 ⬝ᵥ w) * ∑ c : C, F q b c * ψ (w,c) else 0 := by
    by_cases h : x = w
    · subst x
      simp only [if_true,Finset.mul_sum,mul_assoc]
    · simp only [if_neg h,zero_mul,Finset.sum_const_zero]
  simp only [hTerm,Finset.sum_ite_eq',Finset.mem_univ,if_true,w]
  rfl

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPPauliPreparationTail


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev cvqcPrivate6_Sites (rows cols : ℕ) := Fin rows × Fin (cols-1)
private abbrev cvqcPrivate6_Cell (rows cols : ℕ) := (cvqcPrivate6_Sites rows cols → Bool) × Qubits rows

/-- The Pauli trap certificate considers only copies whose inputs were
untouched by the defective source sites. It is indexed by the original
copy and its private trap color. -/
def nativePreparationPauliPass {I : Type*} [DecidableEq I] (changed : Finset I) (rows cols : I → ℕ)
    (flip : ∀ i, cvqcPrivate6_Sites (rows i) (cols i) → Bool) (i : I) (color : Bool) : Bool :=
  if i ∈ changed then true else decide (TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip i) color)

/-- The actual fixed-Pauli recorded copy factors discharge the physical
trap-zero condition for every unaffected copy. Copies changed by RSP
remain arbitrary subnormalized vectors. -/
theorem nativePreparationPauliFactor_trap_zero {I : Type*} [DecidableEq I]
    (changed : Finset I) (rows cols : I → ℕ) (flip sign : ∀ i, cvqcPrivate6_Sites (rows i) (cols i) → Bool)
    (i : I) (color : Bool) (B : MBQCCopyReplay) (hRows : B.rows = rows i) (hTrap : B.choice = .trap color)
    (hReject : nativePreparationPauliPass changed rows cols flip i color = false) :
    TrapCopy.trapPauliCopyVector (rows i) (cols i) color B (flip i) (sign i) = 0 := by
  by_cases hChanged : i ∈ changed
  · simp [nativePreparationPauliPass,hChanged] at hReject
  · apply TrapCopy.trapPauliCopyVector_color_zero B hRows color
    · exact hTrap
    · simpa [nativePreparationPauliPass,hChanged] using hReject

/-- A bank with high fixed-Pauli support outside the RSP fault set has
exponentially small native accepted mass. Its trap-zero premise is
proved from the actual raw-replayed trap-copy vectors in brickwork order. -/
theorem nativeAccepted_pauliPreparationBank_le {I E R B O : Type*} {n : ℕ}
    [Fintype I] [DecidableEq I] [Fintype E] [Fintype R] [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O]
    (bank changed support : Finset I) (size : ℕ) (hBank : bank.card = 2*size) (hSupport : support ⊆ bank)
    (rows cols : I → ℕ) (flip sign : ∀ i, cvqcPrivate6_Sites (rows i) (cols i) → Bool)
    (hDetect : ∀ i ∈ support, i ∉ changed ∧ ∃ v, flip i v = true)
    (P : Prover) (start rounds : ℕ)
    (next : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript → Str)
    (output : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript → Option O)
    (history : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript)
    (place : Matrix (Qubits P.n) B ℂ) (hPlace : placeᴴ * place = 1)
    (coords : (E × (Fin n → ZMod 2)) ≃ (∀ i, cvqcPrivate6_Cell (rows i) (cols i)))
    (u : Finset I → (I → Bool) → ∀ i, EuclideanSpace ℂ (cvqcPrivate6_Cell (rows i) (cols i)))
    (hU : ∀ real colors i, ‖u real colors i‖ ≤ 1)
    (hTrap : ∀ real colors i, i ∈ bank \ real → i ∉ changed → ∃ B : MBQCCopyReplay,
      B.rows = rows i ∧ B.choice = .trap (colors i) ∧ u real colors i =
        WithLp.toLp 2 (TrapCopy.trapPauliCopyVector (rows i) (cols i) (colors i) B (flip i) (sign i)))
    (aux : R → ℂ) (K : Matrix B ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    let Ω := ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)
    let ρ (real : Finset I) (colors : I → Bool) (x z : W) :=
      place * recordedCiphertextInput (factoredRecordedVector coords (u real colors)) aux K x z * placeᴴ
    let mass (real : Finset I) (colors : I → Bool) := (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W, ∑ o,
      (nativeAcceptedOutput P (next real colors x z) (output real colors x z) start rounds
        (history real colors x z) (ρ real colors x z) o).re
    (∑ real ∈ bank.powersetCard size, (((2 : ℝ)^Fintype.card I)⁻¹ * ∑ colors : I → Bool, mass real colors)) /
      (bank.powersetCard size).card ≤ refMass Ω K * (3 / 4 : ℝ)^support.card := by
  let passes := nativePreparationPauliPass changed rows cols flip
  have hD : ∀ i ∈ support, ∃ d, passes i d = false := by
    intro i hi
    obtain ⟨hChanged,v,hFlip⟩ := hDetect i hi
    refine ⟨TrapCopy.brickColor v,?_⟩
    have hFail : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip i) (TrapCopy.brickColor v) := by
      intro h
      exact Bool.noConfusion (hFlip.symm.trans (h v (Finset.mem_univ v) rfl))
    simp [passes,nativePreparationPauliPass,hChanged,hFail]
  have hZero : ∀ real colors i, i ∈ bank \ real → passes i (colors i) = false → u real colors i = 0 := by
    intro real colors i hi hReject
    have hChanged : i ∉ changed := by
      intro h
      simp [passes,nativePreparationPauliPass,h] at hReject
    obtain ⟨B,hRows,hChoice,hLocal⟩ := hTrap real colors i hi hChanged
    rw [hLocal,nativePreparationPauliFactor_trap_zero changed rows cols flip sign i (colors i) B hRows hChoice hReject]
    rfl
  exact nativeAccepted_preparationBank_le bank support size hBank hSupport passes hD P start rounds next output
    history place hPlace coords u hU hZero aux K

end

end QSampVerif.NativeFixedTranscript

end


