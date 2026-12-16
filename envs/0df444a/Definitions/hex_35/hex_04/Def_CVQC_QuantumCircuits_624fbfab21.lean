-- Prove2me | Definitions.hex_35.hex_04.Def_CVQC_QuantumCircuits_624fbfab21
-- name    : CVQC_QuantumCircuits_624fbfab21
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:36:09.138491+00:00
-- url     : https://prove2.me/theorems/35049294-6795-59fd-8d98-27c05a761b7c
-- title:
--   Encoding of native evaluation programs
-- statement:
--   - **Program Encoding.** Byte form of one gate record. Single-wire gates have an all-zero second operand.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeProgramEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeProgramEncoding.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeProgramEncoding.lean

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

import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_f4.hex_80.Def_CVQC_QuantumCircuits_406c54402f
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110



set_option autoImplicit false

namespace QSampVerif.NativeProgramEncoding

open QAlgorithms QAlgorithms.Complexity TicketWordAssembly

/-- The unary-width one-hot record for one position. -/
def oneHot (size index : ℕ) : Str :=
  List.replicate index false ++ [true] ++ List.replicate (size - index - 1) false

theorem address_none (n : ℕ) :
    List.ofFn (NativeProgrammableReadout.address (none : Option (Fin n))) = List.replicate n false := by
  change List.ofFn (fun _ : Fin n => false) = _
  rw [List.ofFn_const]

theorem address_some (n : ℕ) (i : Fin n) :
    List.ofFn (NativeProgrammableReadout.address (some i)) = oneHot n i.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [List.ofFn_succ]
      have h : (fun j : Fin n => NativeProgrammableReadout.address (some (0 : Fin (n + 1))) j.succ) =
        fun _ => false := by
        funext j
        simpa only [NativeProgrammableReadout.address, Option.some.injEq, decide_eq_false_iff_not] using
          (Ne.symm (Fin.succ_ne_zero j))
      rw [h]
      simp [oneHot, NativeProgrammableReadout.address]
    · rw [List.ofFn_succ]
      have h : (fun j : Fin n => NativeProgrammableReadout.address (some i.succ) j.succ) =
          NativeProgrammableReadout.address (some i) := by
        funext j
        simp [NativeProgrammableReadout.address]
      have hStart : NativeProgrammableReadout.address (some i.succ) 0 = false := by
        simp [NativeProgrammableReadout.address]
      rw [h, hStart, ih i]
      simp [oneHot, List.replicate_succ, Nat.add_sub_add_right]

/-- Byte form of one gate record. Single-wire gates have an all-zero second operand. -/
def gateBytes (n : ℕ) (tag : Fin 5) (first second : ℕ) : Str :=
  oneHot 5 tag.val ++ oneHot n first ++ (if tag = 4 then oneHot n second else List.replicate n false)

theorem gate_code {k n : ℕ} (fits : k ≤ n) (g : Instr k) :
    List.ofFn (NativeProgramCode.record (some (Steane.embedInstr (Fin.castLEEmb fits) g))) =
      (match g with
      | .h i => gateBytes n 0 i.val 0
      | .s i => gateBytes n 1 i.val 0
      | .t i => gateBytes n 2 i.val 0
      | .x i => gateBytes n 3 i.val 0
      | .cnot i j _ => gateBytes n 4 i.val j.val) := by
  have app {a b : ℕ} (x₁ : Fin a → Bool) (x₂ : Fin b → Bool) :
      List.ofFn (Fin.addCases x₁ x₂) = List.ofFn x₁ ++ List.ofFn x₂ := List.ofFn_fin_append x₁ x₂
  cases g <;>
    simp [NativeProgramCode.record, NativeProgramCode.opcode, NativeProgramCode.firstWire, NativeProgramCode.secondWire,
      Steane.embedInstr, app, gateBytes, address_some, address_none, List.append_assoc]
  all_goals rfl

private def paddedRows {α : Type} (empty : Str) (encode : α → Str) (word : List α) (slots : ℕ) : Str :=
  (List.ofFn fun s : Fin slots => ((word[s.val]?).map encode).getD empty).flatten

private theorem paddedRows_eq {α : Type} (empty : Str) (encode : α → Str) (word : List α) (slots : ℕ)
    (hLen : word.length ≤ slots) :
    paddedRows empty encode word slots =
      word.flatMap encode ++ RepeatEmitter.repeatPayload (slots - word.length) empty := by
  induction slots generalizing word with
  | zero =>
    have h : word = [] := List.length_eq_zero_iff.mp (by omega)
    subst word
    rfl
  | succ slots ih =>
    cases word with
    | nil => simp [paddedRows, RepeatEmitter.repeatPayload, List.replicate_succ]
    | cons g gs =>
      have h : gs.length ≤ slots := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hLen
      unfold paddedRows
      rw [List.ofFn_succ, List.flatten_cons]
      change encode g ++ paddedRows empty encode gs slots = _
      rw [ih gs h, List.flatMap_cons, List.length_cons, Nat.succ_sub_succ_eq_sub, List.append_assoc]

/-- Slot-major gate program bytes, padded by absent instructions. -/
def gateProgram {n : ℕ} (word : List (Instr n)) (slots : ℕ) : Str :=
  (List.ofFn fun s : Fin slots => List.ofFn (NativeProgramCode.slotCode word slots s)).flatten

/-- Slot-major output address bytes, padded by absent addresses. -/
def readoutProgram {n : ℕ} (wires : List (Fin n)) (slots : ℕ) : Str :=
  (List.ofFn fun s : Fin slots => List.ofFn (NativeProgrammableReadout.address wires[s.val]?)).flatten

theorem gateProgram_eq {n : ℕ} (word : List (Instr n)) (slots : ℕ) (hLen : word.length ≤ slots) :
    gateProgram word slots = word.flatMap (fun g => List.ofFn (NativeProgramCode.record (some g))) ++
      RepeatEmitter.repeatPayload (slots - word.length) (List.replicate (NativeProgramCode.recordWidth n) false) := by
  have h : (fun s : Fin slots => List.ofFn (NativeProgramCode.slotCode word slots s)) =
    fun s => ((word[s.val]?).map (fun g => List.ofFn (NativeProgramCode.record (some g)))).getD
      (List.replicate (NativeProgramCode.recordWidth n) false) := by
    funext s
    unfold NativeProgramCode.slotCode
    cases word[s.val]? <;> simp [NativeProgramCode.record]
  unfold gateProgram
  rw [h]
  exact paddedRows_eq _ _ word slots hLen

private theorem readoutProgram_eq {n : ℕ} (wires : List (Fin n)) (slots : ℕ) (hLen : wires.length ≤ slots) :
    readoutProgram wires slots = wires.flatMap (fun i => oneHot n i.val) ++
      RepeatEmitter.repeatPayload (slots - wires.length) (List.replicate n false) := by
  have h : (fun s : Fin slots => List.ofFn (NativeProgrammableReadout.address wires[s.val]?)) =
    fun s => ((wires[s.val]?).map (fun i => oneHot n i.val)).getD (List.replicate n false) := by
    funext s
    cases wires[s.val]? <;> simp [address_none, address_some]
  unfold readoutProgram
  rw [h]
  exact paddedRows_eq _ _ wires slots hLen

local notation "close" => affineField 1 0

private theorem close_spec (n : ℕ) : close (unary n) = encNat n := by
  rw [affineField_spec, Nat.one_mul, Nat.add_zero]

private theorem pair_fields :
    ∃ left right : Str → Str, PolyTimeComputable left ∧ PolyTimeComputable right ∧
      ∀ a b : Str, left (tup [a, b]) = a ∧ right (tup [a, b]) = b := by
  obtain ⟨l, hl, hsL⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨r, hr, hsR⟩ := TupleFieldEmitter.extractField_polytime 1
  exact ⟨l, r, hl, hr, fun a b => ⟨hsL [] rfl a (tup [b]),
    by simpa [tup] using hsR [a] rfl b []⟩⟩

private theorem triple_fields :
    ∃ first second third : Str → Str, PolyTimeComputable first ∧ PolyTimeComputable second ∧
      PolyTimeComputable third ∧ ∀ a b c : Str,
        first (tup [a, b, c]) = a ∧ second (tup [a, b, c]) = b ∧ third (tup [a, b, c]) = c := by
  obtain ⟨a, hA, hsA⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨b, hB, hsB⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨c, hC, hsC⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨a, b, c, hA, hB, hC, fun x y z => ?_⟩
  exact ⟨hsA [] rfl x (tup [y, z]), by simpa [tup, List.append_assoc] using hsB [x] rfl y (tup [z]),
    by simpa [tup, List.append_assoc] using hsC [x, y] rfl z []⟩

theorem count_rows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ rows : List Str, f (tup rows) = unary rows.length := by
  let token := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hToken : PolyTimeComputable token := StringTransducers.rewriteBits_polytime _ _ _
  obtain ⟨f, hf, hs⟩ := StackMachineComposition.TupleMap.map_polytime hToken
  refine ⟨f, hf, fun rows => ?_⟩
  rw [hs]
  have hTrue (s : Str) : token s = [true] := by simp [token, StringTransducers.rewriteBits]
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [hTrue, ih, unary, List.replicate_succ]

/-- Encode all framed rows under one shared parameter and append enough empty
rows to reach the requested capacity. -/
theorem encodeRows_polytime {encode : Str → Str} (hEncode : PolyTimeComputable encode) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (param empty : Str) (slots : ℕ) (rows : List Str),
        f (tup [param, unary slots, tup rows, empty]) =
          rows.flatMap (fun row => encode (tup [param, row])) ++
            RepeatEmitter.repeatPayload (slots - rows.length) empty := by
  obtain ⟨param, hParam, hsP⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨used, hUsed, hsU⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨rows, hRows, hsR⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨empty, hEmpty, hsE⟩ := TupleFieldEmitter.extractField_polytime 3
  obtain ⟨pair, hPair, hsPair⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨emit, hEmit, hsEmit⟩ := StackMachineComposition.TupleMap.map_polytime hEncode
  obtain ⟨count, hCount, hsCount⟩ := count_rows_polytime
  obtain ⟨diff, hDiff, hsDiff⟩ := UnaryClippedDifference.subtract_polytime true
  obtain ⟨copies, hRepeat, hsRepeat⟩ := RepeatEmitter.repeatPayload_polytime
  let body := emit ∘ pair ∘ (fun w => selfDelim (param w) ++ rows w)
  let missing := diff ∘ (fun w => close (used w) ++ count (rows w))
  let suffix := copies ∘ (fun w => close (missing w) ++ empty w)
  have hClose : PolyTimeComputable close := affineField_polytime _ _
  have hBody : PolyTimeComputable body := hEmit.comp (hPair.comp ((StringTransducers.selfDelim_polytime.comp hParam).append hRows))
  have hMissing : PolyTimeComputable missing := hDiff.comp ((hClose.comp hUsed).append (hCount.comp hRows))
  have hSuffix : PolyTimeComputable suffix := hRepeat.comp ((hClose.comp hMissing).append hEmpty)
  refine ⟨fun w => body w ++ suffix w, hBody.append hSuffix, fun p e s r => ?_⟩
  let w := tup [p, unary s, tup r, e]
  have hp : param w = p := hsP [] rfl p (tup [unary s, tup r, e])
  have hu : used w = unary s := by simpa [w, tup, List.append_assoc] using hsU [p] rfl (unary s) (tup [tup r, e])
  have hr : rows w = tup r := by simpa [w, tup, List.append_assoc] using hsR [p, unary s] rfl (tup r) (tup [e])
  have he : empty w = e := by simpa [w, tup, List.append_assoc] using hsE [p, unary s, tup r] rfl e []
  have hBodySpec : body w = r.flatMap (fun row => encode (tup [p, row])) := by
    change emit (pair (selfDelim (param w) ++ rows w)) = _
    rw [hp, hr, hsPair, hsEmit, List.flatMap_map]
  have hMissingSpec : missing w = unary (s - r.length) := by
    change diff (close (used w) ++ count (rows w)) = _
    rw [hu, hr, close_spec, hsCount, hsDiff]
    rfl
  have hSuffixSpec : suffix w = RepeatEmitter.repeatPayload (s - r.length) e := by
    change copies (close (missing w) ++ empty w) = _
    rw [hMissingSpec, close_spec, he, hsRepeat]
  change body w ++ suffix w = _
  rw [hBodySpec, hSuffixSpec]

theorem gateBytes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (tag : Fin 5) (i j : ℕ),
      f (tup [unary n, SourceGateRecords.record tag.val i j]) = gateBytes n tag i j := by
  obtain ⟨width, record, hWidth, hRecord, hsPair⟩ := pair_fields
  obtain ⟨op, first, second, hOp, hFirst, hSecond, hsFields⟩ := triple_fields
  obtain ⟨hot, hHot, hsHot⟩ := UnaryClippedDifference.oneHot_polytime
  obtain ⟨blank, hBlank, hsBlank⟩ := UnaryClippedDifference.subtract_polytime false
  obtain ⟨pick, hPick, hsPick⟩ := TupleFieldEmitter.extractFieldWithIndex_polytime 4
  let fixedTagWidth := StringTransducers.rewriteBits (unary 5) [] (fun _ => [])
  have hFixed : PolyTimeComputable fixedTagWidth := StringTransducers.rewriteBits_polytime _ _ _
  let tagField := hot ∘ (fun w => tup [fixedTagWidth w, op (record w)])
  let firstField := hot ∘ (fun w => tup [width w, first (record w)])
  let secondField := hot ∘ (fun w => tup [width w, second (record w)])
  let blankField := blank ∘ (fun w => close (width w))
  let emptyCode := selfDelim ∘ blankField
  let opCode := close ∘ op ∘ record
  let secondInput (w : Str) := opCode w ++ (emptyCode w ++ (emptyCode w ++
    (emptyCode w ++ (emptyCode w ++ selfDelim (secondField w)))))
  let suffix := pick ∘ secondInput
  have hClose : PolyTimeComputable close := affineField_polytime _ _
  have hTag : PolyTimeComputable tagField := hHot.comp (hFixed.tup2 (hOp.comp hRecord))
  have hOperand₁ : PolyTimeComputable firstField := hHot.comp (hWidth.tup2 (hFirst.comp hRecord))
  have hOperand₂ : PolyTimeComputable secondField := hHot.comp (hWidth.tup2 (hSecond.comp hRecord))
  have hE : PolyTimeComputable emptyCode := StringTransducers.selfDelim_polytime.comp (hBlank.comp (hClose.comp hWidth))
  have hC : PolyTimeComputable opCode := hClose.comp (hOp.comp hRecord)
  have hSuffix : PolyTimeComputable suffix := hPick.comp (hC.append
    (hE.append (hE.append (hE.append (hE.append (StringTransducers.selfDelim_polytime.comp hOperand₂))))))
  refine ⟨fun w => tagField w ++ firstField w ++ suffix w, (hTag.append hOperand₁).append hSuffix, fun n tag i j => ?_⟩
  let w := tup [unary n, SourceGateRecords.record tag.val i j]
  have hn : width w = unary n := (hsPair ..).1
  have hr : record w = SourceGateRecords.record tag.val i j := (hsPair ..).2
  obtain ⟨hO, hI, hJ⟩ := hsFields (unary tag.val) (unary i) (unary j)
  have hFixedSpec : fixedTagWidth w = unary 5 := by simp [fixedTagWidth, StringTransducers.rewriteBits]
  have hLeft : tagField w = oneHot 5 tag.val := by
    change hot (tup [fixedTagWidth w, op (record w)]) = _
    rw [hFixedSpec, hr]
    change hot (tup [unary 5, op (tup [unary tag.val, unary i, unary j])]) = _
    rw [hO, hsHot]
    rfl
  have hMid : firstField w = oneHot n i := by
    change hot (tup [width w, first (record w)]) = _
    rw [hn, hr]
    change hot (tup [unary n, first (tup [unary tag.val, unary i, unary j])]) = _
    rw [hI, hsHot]
    rfl
  have hSecondSpec : secondField w = oneHot n j := by
    change hot (tup [width w, second (record w)]) = _
    rw [hn, hr]
    change hot (tup [unary n, second (tup [unary tag.val, unary i, unary j])]) = _
    rw [hJ, hsHot]
    rfl
  have hEmptySpec : emptyCode w = selfDelim (List.replicate n false) := by
    change selfDelim (blank (close (width w))) = _
    rw [hn, close_spec, show encNat n = encNat n ++ unary 0 by simp [unary], hsBlank, Nat.sub_zero]
  have hOpSpec : opCode w = encNat tag.val := by
    change close (op (record w)) = _
    rw [hr]
    change close (op (tup [unary tag.val, unary i, unary j])) = _
    rw [hO, close_spec]
  have hChoice (a b : Str) : pick (encNat tag.val ++ tup [a, a, a, a, b]) = if tag = 4 then b else a := by
    fin_cases tag
    · simpa [tup] using hsPick [] (by decide) a (tup [a, a, a, b])
    · simpa [tup] using hsPick [a] (by simp) a (tup [a, a, b])
    · simpa [tup] using hsPick [a, a] (by simp) a (tup [a, b])
    · simpa [tup] using hsPick [a, a, a] (by simp) a (tup [b])
    · simpa [tup] using hsPick [a, a, a, a] (by simp) b []
  have hRight : suffix w = if tag = 4 then oneHot n j else List.replicate n false := by
    change pick (opCode w ++ (emptyCode w ++ (emptyCode w ++ (emptyCode w ++ (emptyCode w ++ selfDelim (secondField w)))))) = _
    rw [hOpSpec, hEmptySpec, hSecondSpec]
    simpa [tup] using hChoice (List.replicate n false) (oneHot n j)
  change tagField w ++ firstField w ++ suffix w = _
  rw [hLeft, hMid, hRight, gateBytes]

private theorem gateBytes_spec {k n : ℕ} (fits : k ≤ n) (g : Instr k) (f : Str → Str)
    (hs : ∀ (n : ℕ) (tag : Fin 5) (i j : ℕ),
      f (tup [unary n, SourceGateRecords.record tag.val i j]) = gateBytes n tag i j) :
    f (tup [unary n, SourceGateRecords.gateRecord g]) =
      List.ofFn (NativeProgramCode.record (some (Steane.embedInstr (Fin.castLEEmb fits) g))) := by
  rw [gate_code]
  cases g with
  | h i => exact hs n 0 i.val 0
  | s i => exact hs n 1 i.val 0
  | t i => exact hs n 2 i.val 0
  | x i => exact hs n 3 i.val 0
  | cnot i j h => exact hs n 4 i.val j.val

/-- Turn a published Clifford+T circuit into a fixed slot-major gate record bank. -/
theorem gateProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k n slots : ℕ, ∀ fits : k ≤ n, ∀ c : Layered k, c.flatten.length ≤ slots →
      f (tup [unary n, unary slots, encCirc c]) =
        gateProgram (c.flatten.map (Steane.embedInstr (Fin.castLEEmb fits))) slots := by
  obtain ⟨width, budget, src, hWidth, hBudget, hSrc, hsFields⟩ := triple_fields
  obtain ⟨flatten, hFlatten, hsFlat⟩ := CircuitCodeParser.flattenCode_polytime
  obtain ⟨normalize, hNormalize, hsNormalize⟩ := SourceGateRecords.normalizedRecords_polytime
  obtain ⟨readGate, hReadGate, hsGate⟩ := gateBytes_polytime
  obtain ⟨collect, hCollect, hsCollect⟩ := encodeRows_polytime hReadGate
  obtain ⟨zeros, hZeros, hsZeros⟩ := UnaryClippedDifference.subtract_polytime false
  let normalized := normalize ∘ flatten ∘ src
  let blank := zeros ∘ affineField 2 5 ∘ width
  let pre (w : Str) := tup [width w, budget w] ++ tup [normalized w, blank w]
  have hNorm : PolyTimeComputable normalized := hNormalize.comp (hFlatten.comp hSrc)
  have hBlank : PolyTimeComputable blank := hZeros.comp ((affineField_polytime _ _).comp hWidth)
  have hPre : PolyTimeComputable pre := (hWidth.tup2 hBudget).append (hNorm.tup2 hBlank)
  refine ⟨collect ∘ pre, hCollect.comp hPre, fun k n slots fits c hLen => ?_⟩
  let w := tup [unary n, unary slots, encCirc c]
  obtain ⟨hn, hslots, hc⟩ := hsFields (unary n) (unary slots) (encCirc c)
  have hNormSpec : normalized w = tup (c.flatten.map SourceGateRecords.gateRecord) := by
    change normalize (flatten (src w)) = _
    rw [hc, hsFlat, CircuitCodeParser.flattenCode, hsNormalize k]
  have hBlankSpec : blank w = List.replicate (NativeProgramCode.recordWidth n) false := by
    change zeros (affineField 2 5 (width w)) = _
    rw [hn, affineField_spec, show encNat (2 * n + 5) = encNat (2 * n + 5) ++ unary 0 by simp [unary], hsZeros, Nat.sub_zero]
    congr 1
    unfold NativeProgramCode.recordWidth
    omega
  have hPreSpec : pre w = tup [unary n, unary slots, tup (c.flatten.map SourceGateRecords.gateRecord),
      List.replicate (NativeProgramCode.recordWidth n) false] := by
    change tup [width w, budget w] ++ tup [normalized w, blank w] = _
    rw [hn, hslots, hNormSpec, hBlankSpec]
    simp [tup, List.append_assoc]
  change collect (pre w) = _
  rw [hPreSpec, hsCollect, gateProgram_eq _ _ (by simpa only [List.length_map] using hLen)]
  simp only [List.length_map, List.flatMap_map, gateBytes_spec fits _ readGate hsGate]

/-- Turn the ordered published output wires into fixed slot-major address bytes. -/
theorem readoutProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k n slots : ℕ, ∀ fits : k ≤ n, ∀ wires : List (Fin k), wires.length ≤ slots →
      f (tup [unary n, unary slots, wireList wires]) =
        readoutProgram (wires.map (Fin.castLEEmb fits)) slots := by
  obtain ⟨width, budget, src, hWidth, hBudget, hSrc, hsFields⟩ := triple_fields
  obtain ⟨hot, hHot, hsHot⟩ := UnaryClippedDifference.oneHot_polytime
  obtain ⟨collect, hCollect, hsCollect⟩ := encodeRows_polytime hHot
  obtain ⟨zeros, hZeros, hsZeros⟩ := UnaryClippedDifference.subtract_polytime false
  let blank := zeros ∘ close ∘ width
  let pre (w : Str) := tup [width w, budget w] ++ tup [src w, blank w]
  have hBlank : PolyTimeComputable blank := hZeros.comp ((affineField_polytime _ _).comp hWidth)
  have hPre : PolyTimeComputable pre := (hWidth.tup2 hBudget).append (hSrc.tup2 hBlank)
  refine ⟨collect ∘ pre, hCollect.comp hPre, fun k n slots fits wires hLen => ?_⟩
  let w := tup [unary n, unary slots, wireList wires]
  obtain ⟨hn, hslots, hw⟩ := hsFields (unary n) (unary slots) (wireList wires)
  have hBlankSpec : blank w = List.replicate n false := by
    change zeros (close (width w)) = _
    rw [hn, close_spec, show encNat n = encNat n ++ unary 0 by simp [unary], hsZeros, Nat.sub_zero]
  have hPreSpec : pre w = tup [unary n, unary slots, wireList wires, List.replicate n false] := by
    change tup [width w, budget w] ++ tup [src w, blank w] = _
    rw [hn, hslots, hw, hBlankSpec]
    simp [tup, List.append_assoc]
  change collect (pre w) = _
  rw [hPreSpec, wireList, hsCollect, readoutProgram_eq _ _ (by simpa only [List.length_map] using hLen)]
  simp only [List.length_map, List.flatMap_map, hsHot, oneHot]
  rfl

/-- The classical program containing both the bounded Eval word and its ordered
quantum readout addresses. Both payload sizes are fixed by the public bounds. -/
def evalProgram (n gates reports : ℕ) (E : EvalCircuit) (fits : E.N ≤ n) : Str :=
  tup [gateProgram (NativeEvalProgram.evalWord E fits) gates,
    readoutProgram (E.outW.map (Fin.castLEEmb fits)) reports]

/-- Parse the published Eval circuit output and prepare its fixed native program
registers in deterministic polynomial time. -/
theorem evalProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n gates reports : ℕ) (E : EvalCircuit) (fits : E.N ≤ n),
      E.circ.flatten.length ≤ gates → E.outW.length ≤ reports →
      f (tup [unary n, unary gates, unary reports, E.encode]) = evalProgram n gates reports E fits := by
  obtain ⟨width, hWidth, hsN⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨gates, hGates, hsG⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨reports, hReports, hsR⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨eval, hEval, hsE⟩ := TupleFieldEmitter.extractField_polytime 3
  obtain ⟨_, circuit, out, _, hCirc, hOut, hsBody⟩ := triple_fields
  obtain ⟨encodeGates, hEncodeGates, hsEncodeGates⟩ := gateProgram_polytime
  obtain ⟨encodeReports, hEncodeReports, hsEncodeReports⟩ := readoutProgram_polytime
  let gateArg (w : Str) := tup [width w, gates w] ++ selfDelim (circuit (eval w))
  let outArg (w : Str) := tup [width w, reports w] ++ selfDelim (out (eval w))
  have hGateArg : PolyTimeComputable gateArg := (hWidth.tup2 hGates).append
    (StringTransducers.selfDelim_polytime.comp (hCirc.comp hEval))
  have hOutArg : PolyTimeComputable outArg := (hWidth.tup2 hReports).append
    (StringTransducers.selfDelim_polytime.comp (hOut.comp hEval))
  refine ⟨fun w => tup [encodeGates (gateArg w), encodeReports (outArg w)],
    (hEncodeGates.comp hGateArg).tup2 (hEncodeReports.comp hOutArg), ?_⟩
  intro n g r E fits hG hR
  let w := tup [unary n, unary g, unary r, E.encode]
  have hN : width w = unary n := hsN [] rfl (unary n) (tup [unary g, unary r, E.encode])
  have hg : gates w = unary g := by simpa [w, tup, List.append_assoc] using hsG [unary n] rfl (unary g) (tup [unary r, E.encode])
  have hr : reports w = unary r := by simpa [w, tup, List.append_assoc] using hsR [unary n, unary g] rfl (unary r) (tup [E.encode])
  have he : eval w = E.encode := by simpa [w, tup, List.append_assoc] using hsE [unary n, unary g, unary r] rfl E.encode []
  obtain ⟨_, hc, ho⟩ := hsBody (unary E.N) (encCirc E.circ) (wireList E.outW)
  have hGArg : gateArg w = tup [unary n, unary g, encCirc E.circ] := by
    change tup [width w, gates w] ++ selfDelim (circuit (eval w)) = _
    rw [hN, hg, he, EvalCircuit.encode, hc]
    simp [tup]
  have hRArg : outArg w = tup [unary n, unary r, wireList E.outW] := by
    change tup [width w, reports w] ++ selfDelim (out (eval w)) = _
    rw [hN, hr, he, EvalCircuit.encode, ho]
    simp [tup]
  change tup [encodeGates (gateArg w), encodeReports (outArg w)] = _
  rw [hGArg, hRArg, hsEncodeGates E.N n g fits E.circ hG, hsEncodeReports E.N n r fits E.outW hR]
  rfl

/-- The QFHE efficiency witness supplies all bounded native Eval program bits in
polynomial time from the actual key, circuit description, and ciphertext. -/
theorem schemeEvalProgram_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n gates reports : ℕ) (ek code ct : Str), (fits : (S.eval ek code ct).N ≤ n) →
      (S.eval ek code ct).circ.flatten.length ≤ gates → (S.eval ek code ct).outW.length ≤ reports →
      f (tup [unary n, unary gates, unary reports, tup [ek, code, ct]]) =
        evalProgram n gates reports (S.eval ek code ct) fits := by
  obtain ⟨_, _, _, _, _, _, ⟨build, hBuild, hsBuild⟩, _, _⟩ := hS
  obtain ⟨normalize, hNormalize, hsNormalize⟩ := evalProgram_polytime
  obtain ⟨width, hWidth, hsN⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨gates, hGates, hsG⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨reports, hReports, hsR⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨request, hRequest, hsRequest⟩ := TupleFieldEmitter.extractField_polytime 3
  let input (w : Str) := tup [width w, gates w] ++ tup [reports w, build (request w)]
  have hInput : PolyTimeComputable input := (hWidth.tup2 hGates).append (hReports.tup2 (hBuild.comp hRequest))
  refine ⟨normalize ∘ input, hNormalize.comp hInput, ?_⟩
  intro n g r ek code ct fits hG hR
  let req := tup [ek, code, ct]
  let w := tup [unary n, unary g, unary r, req]
  have hN : width w = unary n := hsN [] rfl (unary n) (tup [unary g, unary r, req])
  have hg : gates w = unary g := by simpa [w, tup, List.append_assoc] using hsG [unary n] rfl (unary g) (tup [unary r, req])
  have hr : reports w = unary r := by simpa [w, tup, List.append_assoc] using hsR [unary n, unary g] rfl (unary r) (tup [req])
  have he : request w = req := by simpa [w, tup, List.append_assoc] using hsRequest [unary n, unary g, unary r] rfl req []
  have hSpec : input w = tup [unary n, unary g, unary r, (S.eval ek code ct).encode] := by
    change tup [width w, gates w] ++ tup [reports w, build (request w)] = _
    rw [hN, hg, hr, he, hsBuild ek code ct]
    simp [tup, List.append_assoc]
  change normalize (input w) = _
  rw [hSpec, hsNormalize n g r _ fits hG hR]

private theorem flatten_slots {slots bits : ℕ} (code : Fin slots → Fin bits → Bool) :
    (List.ofFn fun s => List.ofFn (code s)).flatten =
      List.ofFn (fun a : Fin (slots * bits) => code (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) := by
  rw [List.ofFn_mul (m := slots) (n := bits)]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext s
  apply congrArg List.ofFn
  funext j
  have he : (⟨s.val * bits + j.val, by
      have hs := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt s.isLt)
      have hj := j.isLt
      rw [Nat.succ_mul] at hs
      omega⟩ : Fin (slots * bits)) = finProdFinEquiv (s, j) := by
    apply Fin.ext
    change s.val * bits + j.val = j.val + bits * s.val
    ac_rfl
  simp only [he, Equiv.symm_apply_apply]

theorem gateProgram_ofFn {n : ℕ} (word : List (Instr n)) (slots : ℕ) :
    gateProgram word slots = List.ofFn (fun a : Fin (slots * NativeProgramCode.recordWidth n) =>
      NativeProgramCode.slotCode word slots (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) :=
  flatten_slots _

theorem readoutProgram_ofFn {n : ℕ} (wires : List (Fin n)) (slots : ℕ) :
    readoutProgram wires slots = List.ofFn (fun a : Fin (slots * n) =>
      NativeProgrammableReadout.address wires[(finProdFinEquiv.symm a).1.val]? (finProdFinEquiv.symm a).2) :=
  flatten_slots _

private def recordWires (n slots bits : ℕ) : Fin (slots * bits) ↪ Fin (NativeProgramInterpreter.width n slots bits) where
  toFun a := NativeProgramInterpreter.recordWire n slots bits (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  inj' a b he := by
    obtain ⟨⟨s, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective b
    simp only [Equiv.symm_apply_apply] at he
    have h := congrArg Fin.val he
    change n + s.val * bits + i.val = n + t.val * bits + j.val at h
    apply Fin.ext
    change i.val + bits * s.val = j.val + bits * t.val
    simpa only [Nat.mul_comm bits, Nat.add_comm] using
      (Nat.add_left_cancel (show n + (s.val * bits + i.val) = n + (t.val * bits + j.val) by
        simpa only [Nat.add_assoc] using h))

/-- The opcode and operand record wires, in the exact order emitted by the
classical Eval-program compiler. -/
def gateProgramWires {m n gates reports : ℕ} (L : NativeEvalProgram.Layout m n gates reports) :
    Fin (gates * NativeProgramCode.recordWidth n) ↪ Fin m :=
  (recordWires n gates (NativeProgramCode.recordWidth n)).trans L.program

/-- The output-address wires, in the exact order emitted by the classical
Eval-program compiler. -/
def readoutProgramWires {m n gates reports : ℕ} (L : NativeEvalProgram.Layout m n gates reports) :
    Fin (reports * n) ↪ Fin m :=
  (recordWires (n + reports) reports n).trans L.readout

/-- Loading the emitted instruction bytes into the ordered wire bank installs
exactly the gate-code invariant used by the Eval interpreter. -/
theorem hasGateCode_of_loaded {m n gates reports : ℕ} (L : NativeEvalProgram.Layout m n gates reports)
    (word : List (Instr n)) (x : Qubits m)
    (hLoad : ∀ a, x (gateProgramWires L a) = (gateProgram word gates).getD a.val false) :
    NativeEvalProgram.hasGateCode L word x := by
  intro s
  funext j
  have h := hLoad (finProdFinEquiv (s, j))
  change x (L.program (NativeProgramInterpreter.recordWire n gates (NativeProgramCode.recordWidth n)
    (finProdFinEquiv.symm (finProdFinEquiv (s, j))).1 (finProdFinEquiv.symm (finProdFinEquiv (s, j))).2)) = _ at h
  rw [gateProgram_ofFn] at h
  have hBound : (finProdFinEquiv (s, j)).val < (List.ofFn (fun a : Fin (gates * NativeProgramCode.recordWidth n) =>
      NativeProgramCode.slotCode word gates (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)).length := by
    simp only [List.length_ofFn]
    exact (finProdFinEquiv (s, j)).isLt
  rw [List.getD_eq_getElem _ _ hBound] at h
  simpa only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, NativeProgramInterpreter.readRecord,
    Function.comp_apply] using h

/-- Loading the emitted output addresses installs the exact ordered readout
invariant, including all padded slots. -/
theorem hasReadout_of_loaded {m n gates reports : ℕ} (L : NativeEvalProgram.Layout m n gates reports)
    (E : EvalCircuit) (fits : E.N ≤ n) (x : Qubits m)
    (hLoad : ∀ a, x (readoutProgramWires L a) = (readoutProgram (E.outW.map (Fin.castLEEmb fits)) reports).getD a.val false) :
    NativeEvalProgram.hasReadout L (NativeEvalProgram.evalRoute reports E fits) x := by
  intro s
  funext j
  have h := hLoad (finProdFinEquiv (s, j))
  change x (L.readout (NativeProgramInterpreter.recordWire (n + reports) reports n
    (finProdFinEquiv.symm (finProdFinEquiv (s, j))).1 (finProdFinEquiv.symm (finProdFinEquiv (s, j))).2)) = _ at h
  rw [readoutProgram_ofFn] at h
  have hBound : (finProdFinEquiv (s, j)).val < (List.ofFn (fun a : Fin (reports * n) =>
      NativeProgrammableReadout.address (E.outW.map (Fin.castLEEmb fits))[(finProdFinEquiv.symm a).1.val]?
        (finProdFinEquiv.symm a).2)).length := by
    simp only [List.length_ofFn]
    exact (finProdFinEquiv (s, j)).isLt
  rw [List.getD_eq_getElem _ _ hBound] at h
  simpa only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, List.getElem?_map,
    NativeProgramInterpreter.readRecord, NativeEvalProgram.evalRoute, Function.comp_apply] using h

/-- The contiguous payload used when wiring the classical machine's result
directly into the two immutable native Eval program banks. -/
def rawEvalProgram (n gates reports : ℕ) (E : EvalCircuit) (fits : E.N ≤ n) : Str :=
  gateProgram (NativeEvalProgram.evalWord E fits) gates ++ readoutProgram (E.outW.map (Fin.castLEEmb fits)) reports

theorem schemeRawEvalProgram_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n gates reports : ℕ) (ek code ct : Str), (fits : (S.eval ek code ct).N ≤ n) →
      (S.eval ek code ct).circ.flatten.length ≤ gates → (S.eval ek code ct).outW.length ≤ reports →
      f (tup [unary n, unary gates, unary reports, tup [ek, code, ct]]) =
        rawEvalProgram n gates reports (S.eval ek code ct) fits := by
  obtain ⟨build, hBuild, hsBuild⟩ := schemeEvalProgram_polytime hS
  obtain ⟨word, readout, hWord, hReadout, hSpec⟩ := pair_fields
  refine ⟨fun w => word (build w) ++ readout (build w), (hWord.comp hBuild).append (hReadout.comp hBuild), ?_⟩
  intro n gates reports ek code ct fits hG hR
  let w := tup [unary n, unary gates, unary reports, tup [ek, code, ct]]
  change word (build w) ++ readout (build w) = _
  rw [hsBuild n gates reports ek code ct fits hG hR, evalProgram, (hSpec ..).1, (hSpec ..).2]
  rfl

end QSampVerif.NativeProgramEncoding


