-- Prove2me | Definitions.hex_54.hex_66.Def_CVQC_QuantumCircuits_d9984dee02
-- name    : CVQC_QuantumCircuits_d9984dee02
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:40:23.604804+00:00
-- url     : https://prove2.me/theorems/54665b58-6382-54b9-b573-976e4f88f4df
-- title:
--   Literal serialization of native circuit commands
-- statement:
--   - **Literal Serialization.** Polynomial-time addresses for the ordered wires of a fixed gate template.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeLiteralSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeLiteralSerialization.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeLiteralSerialization.lean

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

import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_f4.hex_80.Def_CVQC_QuantumCircuits_406c54402f



set_option autoImplicit false

namespace QSampVerif.NativeLiteralSerialization

open QAlgorithms.Complexity NativeLiteralMatch UnaryTupleArithmetic

noncomputable section

variable {D : Type} {k n : ℕ}

/-- Polynomial-time addresses for the ordered wires of a fixed gate template. -/
def WirePrograms {size : ℕ} {width : D → ℕ} (args : D → Fin k → ℕ)
    (wires : ∀ d, Fin size ↪ Fin (width d)) : Prop :=
  ∃ p : Fin size → (Fin k → ℕ) → ℕ, (∀ i, HasProgram (p i)) ∧
    ∀ d i, p i (args d) = (wires d i).val

/-- Serialize a fixed native circuit on any uniformly computed address tuple. -/
theorem nativeTemplate_polytime {size : ℕ} {width : D → ℕ} {args : D → Fin k → ℕ}
    {wires : ∀ d, Fin size ↪ Fin (width d)} (hWires : WirePrograms args wires)
    (p : Layered size) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (singletonLayers (Steane.embedCircuit (wires d) p)) := by
  obtain ⟨value, hValue, hSpec⟩ := hWires
  obtain ⟨address, hAddress, ha⟩ := NativeTemplateStream.wireList_polytime args wires value hValue hSpec
  obtain ⟨remap, hRemap, hr⟩ := NativeRoundSerializer.remapCircuit_polytime
  have hEq : StringTransducers.rewriteBits (encCirc p) [] (fun _ => []) = fun _ => encCirc p := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hConst : PolyTimeComputable (fun _ => encCirc p) := hEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨remap ∘ (fun w => tup [address w, encCirc p]), hRemap.comp (hAddress.tup2 hConst), fun d => ?_⟩
  change remap (tup [address (input (args d)), encCirc p]) = _
  rw [ha, hr]

private theorem templateWord_polytime {size : ℕ} {width : D → ℕ} {args : D → Fin k → ℕ}
    {wires : ∀ d, Fin size ↪ Fin (width d)} (hWires : WirePrograms args wires)
    (p : List (RealInstr size)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = PhysicalEmitter.encodeWord (p.map (RealInstr.embed (wires d))) := by
  obtain ⟨value, hValue, hWire⟩ := hWires
  choose g hg hSpec using hValue
  let field (i : Fin size) := TicketWordAssembly.affineField 1 0 ∘ g i
  have hField (i : Fin size) : PolyTimeComputable (field i) :=
    (TicketWordAssembly.affineField_polytime _ _).comp (hg i)
  obtain ⟨f, hf, hs⟩ := TicketWordAssembly.fixedWordFromWires_polytime field hField p
  refine ⟨f, hf, fun d => hs (input (args d)) _ (wires d) (fun i => ?_)⟩
  simp only [field, Function.comp_apply, hSpec, TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero, hWire]

theorem choice_polytime {args : D → Fin k → ℕ} {b : D → Bool}
    {select : (Fin k → ℕ) → ℕ} (hSelect : HasProgram select)
    (hs : ∀ d, select (args d) = if b d then 1 else 0)
    {f₀ f₁ : Str → Str} (h₀ : PolyTimeComputable f₀) (h₁ : PolyTimeComputable f₁) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = if b d then f₁ (input (args d)) else f₀ (input (args d)) := by
  obtain ⟨value, hV, hv⟩ := hSelect
  obtain ⟨choose, hC, hc⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let head := TicketWordAssembly.affineField 1 0 ∘ value
  have hHead : PolyTimeComputable head := (TicketWordAssembly.affineField_polytime 1 0).comp hV
  refine ⟨choose ∘ (fun w => head w ++ tup [f₀ w, f₁ w]), hC.comp (hHead.append (h₀.tup2 h₁)), fun d => ?_⟩
  let w := input (args d)
  have he : head w = encNat (if b d then 1 else 0) := by
    simp [head, w, hv, hs, TicketWordAssembly.affineField_spec]
  change choose (head w ++ tup [f₀ w, f₁ w]) = _
  rw [he]
  cases hb : b d
  · simpa [hb, tup] using hc [] (f₀ w) (selfDelim (f₁ w))
  · simpa [hb, tup] using hc [f₀ w] (f₁ w) []

/-- The matched pattern includes the target bit in the closed-reflection stage. -/
def expandedPattern (L : Layout n) : List (Fin n × Bool) := L.pattern ++ [(L.target, true)]

def flagWires (L : Layout n) (i : Fin ((expandedPattern L).length + 1)) : Fin 3 ↪ Fin n :=
  ⟨![L.flags i, L.zero, L.borrow], by
    rw [← List.nodup_ofFn]
    change [L.flags i, L.zero, L.borrow].Nodup
    simp [L.flags_ne_zero i, L.flags_ne_borrow i, L.zero_ne_borrow]⟩

def targetWire (L : Layout n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => L.target, fun _ _ _ => Subsingleton.elim ..⟩

/-- Ordered wire placement for one bit in the running pattern conjunction. -/
def rowWires (L : Layout n) (i : Fin (expandedPattern L).length) : Fin 5 ↪ Fin n :=
  let t := (expandedPattern L).get i
  let prev := L.flags i.castSucc
  let next := L.flags i.succ
  ⟨![prev, t.1, next, L.zero, L.borrow], by
    rw [← List.nodup_ofFn]
    change [prev, t.1, next, L.zero, L.borrow].Nodup
    have ht : t ∈ expandedPattern L := List.get_mem _ _
    have hPrev : t.1 ≠ prev := L.data_ne_flags t ht _
    have hNext : t.1 ≠ next := L.data_ne_flags t ht _
    have hPN : prev ≠ next := by
      intro he
      have h := congrArg Fin.val (L.flags.injective he)
      change i.val = i.val + 1 at h
      omega
    have hZ := L.data_ne_zero t ht
    have hA := L.data_ne_borrow t ht
    simp [Ne.symm hPrev, hNext, hPN, hZ, hA, prev, next, L.flags_ne_zero i.castSucc,
      L.flags_ne_zero i.succ, L.flags_ne_borrow i.castSucc, L.flags_ne_borrow i.succ, L.zero_ne_borrow]⟩

private def rowTemplate (sign : Bool) : List (RealInstr 5) :=
  if sign then RealInstr.ccxWord 0 1 2
  else RealInstr.xWord 1 3 4 ++ RealInstr.ccxWord 0 1 2 ++ RealInstr.xWord 1 3 4

private theorem rowTemplate_eq (L : Layout n) (i : Fin (expandedPattern L).length) :
    let p := expandedPattern L
    let bit := (p.get i).2
    (rowTemplate bit).map (RealInstr.embed (rowWires L i)) =
      if bit then RealInstr.ccxWord (L.flags i.castSucc) (p.get i).1 (L.flags i.succ)
      else RealInstr.xWord (p.get i).1 L.zero L.borrow ++
        RealInstr.ccxWord (L.flags i.castSucc) (p.get i).1 (L.flags i.succ) ++
        RealInstr.xWord (p.get i).1 L.zero L.borrow := by
  dsimp only [rowTemplate]
  split <;> rfl

private def realWord (L : Layout n) : List (RealInstr n) :=
  [.h L.target] ++ RealInstr.basisReflectionWord (expandedPattern L) L.flags L.zero L.borrow ++ [.h L.target]

private theorem circuit_eq_realWord (L : Layout n) :
    NativeLiteralMatch.circuit L = nativeLayeredWord (realWord L) := by
  simp [NativeLiteralMatch.circuit, realWord, expandedPattern, nativeLayeredWord, singletonLayers, List.flatMap_append,
    nativeGateWord]

private theorem realWord_possible (L : Layout n) : ∀ g ∈ realWord L, g.DistinctWires := by
  have h := RealInstr.basisReflectionWord_distinct (expandedPattern L) L.flags L.zero L.borrow
    L.zero_ne_borrow L.flags_ne_zero L.flags_ne_borrow L.data_ne_zero L.data_ne_borrow L.data_ne_flags
  intro g hg
  simp only [realWord, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | hmem) | rfl
  · trivial
  · exact h g hmem
  · trivial

/-- A full variable-width literal match serializes from its ordered address
programs and the expected bit at each pattern position. -/
theorem circuit_polytime {width : D → ℕ} (args : D → Fin k → ℕ) (L : ∀ d, Layout (width d))
    (size : (Fin k → ℕ) → ℕ) (hSize : HasProgram size)
    (hLength : ∀ d, size (args d) = (expandedPattern (L d)).length)
    (hHad : WirePrograms args (fun d => targetWire (L d)))
    (hHead : WirePrograms args (fun d => flagWires (L d) 0))
    (hPhase : WirePrograms args (fun d => flagWires (L d) (Fin.last (expandedPattern (L d)).length)))
    (hRows : WirePrograms (fun r : Σ d, Fin (expandedPattern (L d)).length => Fin.snoc (args r.1) r.2.val)
      (fun r => rowWires (L r.1) r.2))
    (index : (Fin (k + 1) → ℕ) → ℕ) (hIndex : HasProgram index)
    (hIndexSpec : ∀ r : Σ d, Fin (expandedPattern (L d)).length,
      index (Fin.snoc (args r.1) r.2.val) = if ((expandedPattern (L r.1)).get r.2).2 then 1 else 0) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d, f (input (args d)) = encCirc (NativeLiteralMatch.circuit (L d)) := by
  let rowArgs (r : Σ d, Fin (expandedPattern (L d)).length) : Fin (k + 1) → ℕ := Fin.snoc (args r.1) r.2.val
  let bit (r : Σ d, Fin (expandedPattern (L d)).length) := ((expandedPattern (L r.1)).get r.2).2
  obtain ⟨row0, hRow0, hZero⟩ := templateWord_polytime hRows (rowTemplate false)
  obtain ⟨row1, hRow1, hOne⟩ := templateWord_polytime hRows (rowTemplate true)
  obtain ⟨row, hRow, hRowSpec⟩ := choice_polytime (args := rowArgs) (b := bit) hIndex hIndexSpec hRow0 hRow1
  obtain ⟨allRows, hAll, hAllSpec⟩ := NativeTemplateStream.indexedTupleRows_polytime hRow hSize
  obtain ⟨had, hHad, hHadSpec⟩ := templateWord_polytime hHad [RealInstr.h 0]
  obtain ⟨start, hStart, hStartSpec⟩ := templateWord_polytime hHead (RealInstr.xWord 0 1 2)
  obtain ⟨phase, hPhase, hPhaseSpec⟩ := templateWord_polytime hPhase (RealInstr.zWord 0 1 2)
  obtain ⟨reverse, hReverse, hReversed⟩ := GateWordReverse.reverseReal_polytime
  let forward := fun w => start w ++ allRows w
  have hForward : PolyTimeComputable forward := hStart.append hAll
  let realCode := fun w => had w ++ forward w ++ phase w ++ reverse (forward w) ++ had w
  have hCode : PolyTimeComputable realCode :=
    (((hHad.append hForward).append hPhase).append (hReverse.comp hForward)).append hHad
  obtain ⟨emit, hEmit, hEmitted⟩ := NativeCircuitEmitter.nativeLayeredWord_polytime
  refine ⟨emit ∘ realCode, hEmit.comp hCode, fun d => ?_⟩
  let p := expandedPattern (L d)
  let rows := RealInstr.basisReflectionRows p (L d).flags (L d).zero (L d).borrow
  let computation := RealInstr.xWord ((L d).flags 0) (L d).zero (L d).borrow ++ rows.flatten
  let rowWord (i : Fin p.length) :=
    let toffoli := RealInstr.ccxWord ((L d).flags i.castSucc) (p.get i).1 ((L d).flags i.succ)
    if (p.get i).2 then toffoli else
      RealInstr.xWord (p.get i).1 (L d).zero (L d).borrow ++ toffoli ++
      RealInstr.xWord (p.get i).1 (L d).zero (L d).borrow
  have hRowsRaw : allRows (input (args d)) = PhysicalEmitter.encodeWord rows.flatten := by
    rw [hAllSpec, hLength, ← TicketRows.finRange_values, List.flatMap_map]
    have hFlat : rows.flatten = (List.finRange p.length).flatMap rowWord := by
      simp only [rows, RealInstr.basisReflectionRows, List.ofFn_eq_map, List.flatMap_def, rowWord]
      rfl
    rw [hFlat, PhysicalEmitter.encodeWord, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i hi
    have hr := hRowSpec ⟨d, i⟩
    change row (input (Fin.snoc (args d) i.val)) = _ at hr
    rw [hr, hZero, hOne]
    have ht := rowTemplate_eq (L d) i
    change (rowTemplate (bit ⟨d, i⟩)).map (RealInstr.embed (rowWires (L d) i)) = rowWord i at ht
    change _ = PhysicalEmitter.encodeWord (rowWord i)
    cases hb : bit ⟨d, i⟩
    · rw [hb] at ht
      simpa only [hb, Bool.false_eq_true, if_false] using congrArg PhysicalEmitter.encodeWord ht
    · rw [hb] at ht
      simpa only [hb, if_true] using congrArg PhysicalEmitter.encodeWord ht
  have hForwardRaw : forward (input (args d)) = PhysicalEmitter.encodeWord computation := by
    unfold forward
    rw [hStartSpec, hRowsRaw,
      show (RealInstr.xWord 0 1 2).map (RealInstr.embed (flagWires (L d) 0)) =
        RealInstr.xWord ((L d).flags 0) (L d).zero (L d).borrow from rfl]
    simp [computation, PhysicalEmitter.encodeWord, List.flatMap_append]
  have hReal : realCode (input (args d)) = PhysicalEmitter.encodeWord (realWord (L d)) := by
    unfold realCode
    rw [hHadSpec, hForwardRaw, hPhaseSpec, hReversed]
    let phaseWord := RealInstr.zWord ((L d).flags (Fin.last p.length)) (L d).zero (L d).borrow
    have hReflect : RealInstr.basisReflectionWord p (L d).flags (L d).zero (L d).borrow =
        computation ++ phaseWord ++ computation.reverse :=
      RealInstr.basisReflectionWord_eq_rows p (L d).flags (L d).zero (L d).borrow
    have hWord : realWord (L d) = [.h (L d).target] ++ (computation ++ phaseWord ++ computation.reverse) ++
        [.h (L d).target] := congrArg (fun u => [.h (L d).target] ++ u ++ [.h (L d).target]) hReflect
    rw [hWord]
    rw [show (RealInstr.zWord 0 1 2).map
      (RealInstr.embed (flagWires (L d) (Fin.last p.length))) =
      RealInstr.zWord ((L d).flags (Fin.last p.length)) (L d).zero (L d).borrow from rfl]
    simp [targetWire, RealInstr.embed, PhysicalEmitter.encodeWord, List.flatMap_append, List.append_assoc, phaseWord]
    rfl
  change emit (realCode (input (args d))) = _
  rw [hReal, hEmitted _ _ (realWord_possible (L d)), circuit_eq_realWord]

end

end QSampVerif.NativeLiteralSerialization


