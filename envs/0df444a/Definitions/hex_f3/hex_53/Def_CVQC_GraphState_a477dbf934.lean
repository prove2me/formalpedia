-- Prove2me | Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
-- name    : CVQC_GraphState_a477dbf934
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:02:49.193296+00:00
-- url     : https://prove2.me/theorems/f3534496-0efa-5267-a02b-335a23528fa0
-- title:
--   MBQC Copy Modes
-- statement:
--   - **MBQC Copy Modes.** A preparation graph has public dimensions and a private copy choice. The real angle table is in the same column-major vertex order as the retained source keys.
--   - **MBQC Private Copy Plans.** Produce the original chronological real/trap plan table from the secret trap membership and independent color tape on one public geometry.
--   - **MBQC Compiled Plan.** Serialize the compiled brickwork angles in the same column-major order as the source preparation and masked key table. The terminal column reserves a zero entry on each row and sends its own pad command.
--   - **MBQC Layouts.** Place each copy in the next vertex block, mask block, and consecutive public rounds, after the original source and tag phase.
--
--   The corresponding formal source files are [Lem_QSampVerif_MBQCCopyModes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyModes.lean), [Lem_QSampVerif_MBQCPrivateCopyPlans](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPrivateCopyPlans.lean), [Lem_QSampVerif_MBQCCompiledPlan](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCompiledPlan.lean), [Lem_QSampVerif_MBQCLayouts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCLayouts.lean), [Lem_QSampVerif_MBQCVerifierPlans](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCVerifierPlans.lean), [Lem_QSampVerif_MBQCVerifierPlanFacts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCVerifierPlanFacts.lean), [Lem_QSampVerif_MBQCCopyReveal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyReveal.lean), [Lem_QSampVerif_MBQCOutputAddresses](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCOutputAddresses.lean), [Lem_QSampVerif_MBQCOutputRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCOutputRecords.lean), [Lem_QSampVerif_MBQCPlacedSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPlacedSchedule.lean), [Lem_QSampVerif_MBQCPlacedEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPlacedEncoding.lean), [Lem_QSampVerif_MBQCSourceFaultSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCSourceFaultSupport.lean), [Lem_QSampVerif_NativeMBQCOriginalInitialPadCoins](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalInitialPadCoins.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyModes.lean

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

import Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyModes


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest MBQCPadWord

theorem sourceMode_at (s : RSPCopyShape) {r c : ℕ} (hr : r < s.rows) (hc : c < s.columns) :
    s.modes[c*s.rows+r]? = some (RSPCopyShape.inputMode s.trapColor r c) := by
  let before : RSPCopyShape := {s with columns := c}
  let row := (List.range s.rows).map (fun j => RSPCopyShape.inputMode s.trapColor j c)
  let after := ((List.range (s.columns-(c+1))).map ((c+1)+·)).flatMap fun j =>
    (List.range s.rows).map (fun i => RSPCopyShape.inputMode s.trapColor i j)
  have hColumns : List.range s.columns = List.range c ++ c :: ((List.range (s.columns-(c+1))).map ((c+1)+·)) := by
    conv_lhs => rw [show s.columns = c+1+(s.columns-(c+1)) by omega]
    rw [List.range_add,List.range_succ (n := c),List.append_assoc]
    rfl
  have hSplit : s.modes = before.modes ++ (row ++ after) := by
    unfold RSPCopyShape.modes
    rw [hColumns]
    simp only [List.flatMap_append,List.flatMap_cons]
    rfl
  have hLen : before.modes.length = c*s.rows := by simp only [RSPCopyShape.modes_length,before,Nat.mul_comm]
  rw [hSplit,List.getElem?_append_right (by rw [hLen]; omega),hLen,Nat.add_sub_cancel_left]
  have hr' : r < row.length := by simpa only [row,List.length_map,List.length_range] using hr
  rw [List.getElem?_append_left hr']
  change (List.map (fun j => RSPCopyShape.inputMode s.trapColor j c) (List.range s.rows))[r]? = _
  rw [List.getElem?_map,List.getElem?_range hr]
  rfl

/-- A preparation graph has public dimensions and a private copy choice.
The real angle table is in the same column-major vertex order as the
retained source keys. Terminal angles are reserved fields. -/
structure MBQCCopyPlan where
  shape : RSPCopyShape
  angles : List (ZMod 8)

namespace MBQCCopyPlan

def choice (p : MBQCCopyPlan) : MBQCCopyChoice :=
  match p.shape.trapColor with
  | none => .real fun r c => p.angles.getD (c*p.shape.rows+r) 0
  | some color => .trap color

def modeTable (p : MBQCCopyPlan) : List Str :=
  match p.shape.trapColor with
  | none => p.angles.map fun a => List.ofFn (MBQCHorizontalMode.real a).bits
  | some _ => p.shape.modes.map fun m => List.ofFn (MBQCHorizontalMode.trap m.codeBit).bits

def encode (p : MBQCCopyPlan) : Str :=
  tup [p.shape.encode,tup (p.angles.map fun a => List.ofFn (phaseBits a))]

def Valid (p : MBQCCopyPlan) : Prop := p.shape.trapColor = none → p.angles.length = p.shape.rows*p.shape.columns

theorem modeTable_length (p : MBQCCopyPlan) (hp : p.Valid) :
    p.modeTable.length = p.shape.rows * p.shape.columns := by
  cases h : p.shape.trapColor with
  | none => simpa [modeTable,h] using hp h
  | some c => simp [modeTable,h]

theorem modeTable_at (p : MBQCCopyPlan) (hp : p.Valid) {r c : ℕ} (hr : r < p.shape.rows) (hc : c < p.shape.columns) :
    p.modeTable[c*p.shape.rows+r]? = some (List.ofFn (p.choice.mode r c).bits) := by
  cases h : p.shape.trapColor with
  | none =>
    have hArea := Nat.mul_le_mul_right p.shape.rows (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at hArea
    have hi : c*p.shape.rows+r < p.angles.length := by rw [hp h,Nat.mul_comm p.shape.rows p.shape.columns]; omega
    simp only [modeTable,choice,h,List.getElem?_map,MBQCCopyChoice.mode]
    rw [List.getElem?_eq_getElem hi,List.getD_eq_getElem _ _ hi]
    rfl
  | some color =>
    simp only [modeTable,choice,h,List.getElem?_map,MBQCCopyChoice.mode]
    rw [sourceMode_at _ hr hc]
    simp only [Option.map_some,RSPCopyShape.inputMode,h]
    generalize (decide ((r+c)%2 = 1) == color) = checked
    cases checked <;> rfl

/-- Generate the literal per-vertex mode words from the same private plan
that supplies the source graph modes. -/
theorem modeTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ p : MBQCCopyPlan, f p.encode = tup p.modeTable := by
  obtain ⟨modes,hModes,hm⟩ := RSPCopyShape.modes_polytime
  obtain ⟨lookup,hLookup,hAt⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  let colorFlag (w : Str) := unary (w.getD 0 false).toNat
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 2 colorFlag
  let info := outer 0
  let color := outer 0 ∘ outer 0 ∘ info
  have hColor : PolyTimeComputable color := (hOuter 0).comp ((hOuter 0).comp (hOuter 0))
  let trapTable := StringTransducers.rewriteBits [] [] (fun t => selfDelim (List.ofFn (MBQCHorizontalMode.trap t).bits))
  have hTrap : PolyTimeComputable trapTable := StringTransducers.rewriteBits_polytime ..
  let angle := selfDelim ∘ (fun (w : Str) => false :: w)
  have hAngle : PolyTimeComputable angle := StringTransducers.selfDelim_polytime.comp (StringTransducers.prepend_polytime [false])
  obtain ⟨angleTable,hAngleTable,ha⟩ := StackMachineComposition.TupleMap.map_polytime hAngle
  let real (w : Str) := angleTable (outer 1 w)
  let trap (w : Str) := trapTable (modes (info w))
  have hReal : PolyTimeComputable real := hAngleTable.comp (hOuter 1)
  have hTraps : PolyTimeComputable trap := hTrap.comp (hModes.comp (hOuter 0))
  refine ⟨fun w => lookup (tup [flag (color w),tup [real w,trap w]]),
    hLookup.comp ((hFlag.comp hColor).tup2 (hReal.tup2 hTraps)),?_⟩
  intro p
  let angles := tup (p.angles.map fun a => List.ofFn (phaseBits a))
  let w := p.encode
  have hInfo : info w = p.shape.encode := hO 0 ![p.shape.encode,angles]
  have hAngles : outer 1 w = angles := hO 1 ![p.shape.encode,angles]
  let shapeHeader := tup [RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  have hInner : outer 0 p.shape.encode = shapeHeader := hO 0 ![shapeHeader,unary p.shape.columns]
  have hColorEq : color w = RSPCopyShape.colorBits p.shape.trapColor := by
    change outer 0 (outer 0 (info w)) = _
    rw [hInfo,hInner]
    exact hO 0 ![RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  change lookup (tup [flag (color w),tup [real w,trap w]]) = _
  rw [hColorEq,hf _ (by cases p.shape.trapColor <;> rfl)]
  cases h : p.shape.trapColor with
  | none =>
    change lookup (tup [unary 0,tup [real w,trap w]]) = _
    rw [hAt _ 0 (by change 0 < 2; decide)]
    change angleTable (outer 1 w) = _
    rw [hAngles,ha]
    have hWord (a : ZMod 8) : angle (List.ofFn (phaseBits a)) = selfDelim (List.ofFn (MBQCHorizontalMode.real a).bits) := by
      simp only [angle,Function.comp_apply,MBQCHorizontalMode.bits,List.ofFn_succ]
      rfl
    simp only [List.flatMap_map,hWord,modeTable,h,tup]
  | some c =>
    change lookup (tup [unary 1,tup [real w,trap w]]) = _
    rw [hAt _ 1 (by change 1 < 2; decide)]
    change trapTable (modes (info w)) = _
    rw [hInfo,hm]
    simp only [trapTable,StringTransducers.rewriteBits,rspModeWord,modeTable,h,tup,List.flatMap_map,
      List.nil_append,List.append_nil]

end MBQCCopyPlan

def mbqcPlanModeTable (ps : List MBQCCopyPlan) : List Str := ps.flatMap MBQCCopyPlan.modeTable

def MBQCCopyPlan.vertexCount (p : MBQCCopyPlan) : ℕ := p.shape.columns * p.shape.rows

theorem mbqcPlanModeTable_length (ps : List MBQCCopyPlan) (valid : ∀ p ∈ ps, p.Valid) :
    (mbqcPlanModeTable ps).length = (ps.map MBQCCopyPlan.vertexCount).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := valid p (List.mem_cons_self ..)
    have ht := ih (fun p hi => valid p (List.mem_cons_of_mem _ hi))
    simp only [mbqcPlanModeTable,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,p.modeTable_length hp]
    change p.shape.rows*p.shape.columns + (mbqcPlanModeTable ps).length = _
    rw [ht,MBQCCopyPlan.vertexCount,Nat.mul_comm p.shape.rows p.shape.columns]

/-- The ordered global table agrees with each copy's private instruction,
using the same preceding-vertex count as retained source placement. -/
theorem mbqcPlanModeTable_at (ps : List MBQCCopyPlan) (valid : ∀ p ∈ ps, p.Valid)
    (i : Fin ps.length) (row col : ℕ) (hr : row < ps[i].shape.rows) (hc : col < ps[i].shape.columns) :
    let p := ps[i]
    let before := ((ps.take i.val).map MBQCCopyPlan.vertexCount).sum
    (mbqcPlanModeTable ps)[before+col*p.shape.rows+row]? = some (List.ofFn (p.choice.mode row col).bits) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    revert hr hc
    refine Fin.cases ?_ (fun index => ?_) i
    · intro hr hc
      have hp := valid p (List.mem_cons_self ..)
      have hR : row < p.shape.rows := hr
      have hC : col < p.shape.columns := hc
      have hArea := Nat.mul_le_mul_right p.shape.rows (Nat.succ_le_of_lt hC)
      rw [Nat.succ_mul] at hArea
      have hLocal : col*p.shape.rows+row < p.modeTable.length := by
        rw [p.modeTable_length hp,Nat.mul_comm p.shape.rows p.shape.columns]
        omega
      change (p.modeTable ++ mbqcPlanModeTable ps)[0+col*p.shape.rows+row]? = _
      rw [Nat.zero_add,List.getElem?_append_left hLocal]
      exact p.modeTable_at hp hR hC
    · intro hr hc
      have hp := valid p (List.mem_cons_self ..)
      have validRest (q : MBQCCopyPlan) (hq : q ∈ ps) : q.Valid := valid q (List.mem_cons_of_mem _ hq)
      have hRest := ih validRest index hr hc
      let later := ps[index]
      let i₀ := ((ps.take index.val).map MBQCCopyPlan.vertexCount).sum + col*later.shape.rows+row
      have hLen : p.modeTable.length = p.vertexCount := by rw [p.modeTable_length hp,MBQCCopyPlan.vertexCount,Nat.mul_comm]
      change (p.modeTable ++ mbqcPlanModeTable ps)[(p.vertexCount+((ps.take index.val).map MBQCCopyPlan.vertexCount).sum)+
          col*later.shape.rows+row]? = _
      rw [show (p.vertexCount+((ps.take index.val).map MBQCCopyPlan.vertexCount).sum)+col*later.shape.rows+row =
        p.modeTable.length+i₀ by rw [hLen]; unfold i₀; omega]
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact hRest

theorem mbqcPlanModeTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ps : List MBQCCopyPlan, f (tup (ps.map MBQCCopyPlan.encode)) = tup (mbqcPlanModeTable ps) := by
  obtain ⟨table,hTable,ht⟩ := MBQCCopyPlan.modeTable_polytime
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hTable
  refine ⟨f,hf,fun ps => ?_⟩
  rw [h,List.flatMap_map]
  simp only [ht,mbqcPlanModeTable,tup,List.flatMap_assoc]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCPrivateCopyPlans


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord UnaryTupleArithmetic

def mbqcPrivateCopyPlan (rows cols : ℕ) (angles : List (ZMod 8)) (trap color : Bool) : MBQCCopyPlan :=
  ⟨⟨rows,cols,if trap then some color else none⟩,angles⟩

def mbqcPrivateCopyPlans {n : ℕ} (rows cols : ℕ) (angles : List (ZMod 8)) (traps colors : Qubits n) : List MBQCCopyPlan :=
  List.ofFn fun i => mbqcPrivateCopyPlan rows cols angles (traps i) (colors i)

theorem mbqcPrivateCopyPlans_geometry {n : ℕ} (rows cols : ℕ) (angles : List (ZMod 8)) (traps colors : Qubits n) :
    (mbqcPrivateCopyPlans rows cols angles traps colors).map (fun p => (p.shape.rows,p.shape.columns)) = List.replicate n (rows,cols) := by
  rw [mbqcPrivateCopyPlans,List.map_ofFn]
  simp only [Function.comp_def,mbqcPrivateCopyPlan,List.ofFn_const]

theorem mbqcPrivateCopyPlans_valid {n : ℕ} (rows cols : ℕ) (angles : List (ZMod 8)) (traps colors : Qubits n)
    (ha : angles.length = rows*cols) : ∀ p ∈ mbqcPrivateCopyPlans rows cols angles traps colors, p.Valid := by
  intro p hp
  change p ∈ List.ofFn (fun j => mbqcPrivateCopyPlan rows cols angles (traps j) (colors j)) at hp
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hp
  exact fun _ => ha

def mbqcAnglesWord (angles : List (ZMod 8)) : Str := tup (angles.map fun a => List.ofFn (phaseBits a))

/-- Produce the original chronological real/trap plan table from the
secret trap membership and independent color tape on one public geometry. -/
theorem mbqcPrivateCopyPlans_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n rows cols : ℕ) (angles : List (ZMod 8)) (traps colors : Qubits n),
      f (tup [tup [unary rows,unary cols,mbqcAnglesWord angles,List.ofFn traps,List.ofFn colors],unary n]) =
        tup ((mbqcPrivateCopyPlans rows cols angles traps colors).map MBQCCopyPlan.encode) := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose param hParam hP using (fun j : Fin 5 => tupField_polytime j)
  let slot (j : Fin 5) := param j ∘ field 0
  have hSlot (j : Fin 5) : PolyTimeComputable (slot j) := (hParam j).comp (hField 0)
  let index := field 1
  let address := StringTransducers.rewriteBits [] (false :: encNat 1) (fun b => [b])
  have hAddr : PolyTimeComputable address := StringTransducers.rewriteBits_polytime ..
  let bit (j : Fin 5) (w : Str) := read (address (index w) ++ slot j w)
  have hBit (j : Fin 5) : PolyTimeComputable (bit j) := hRead.comp ((hAddr.comp (hField 1)).append (hSlot j))
  obtain ⟨color,hColor,hc⟩ := FiniteStateReadout.bounded_polytime 2
    (fun w => [w.getD 0 false,w.getD 0 false && w.getD 1 false])
  let choice (w : Str) := color (bit 3 w ++ bit 4 w)
  have hChoice : PolyTimeComputable choice := hColor.comp ((hBit 3).append (hBit 4))
  let shape (w : Str) := tup [tup [choice w,slot 0 w],slot 1 w]
  have hShape : PolyTimeComputable shape := (hChoice.tup2 (hSlot 0)).tup2 (hSlot 1)
  let record (w : Str) := selfDelim (tup [shape w,slot 2 w])
  have hRecord : PolyTimeComputable record := StringTransducers.selfDelim_polytime.comp (hShape.tup2 (hSlot 2))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hRecord
  refine ⟨f,hf,?_⟩
  intro n rows cols angles traps colors
  let a : Fin 5 → Str := ![unary rows,unary cols,mbqcAnglesWord angles,List.ofFn traps,List.ofFn colors]
  let header := tup (List.ofFn a)
  have hCell (i : Fin n) : record (tup [header,unary i.val]) =
      selfDelim (mbqcPrivateCopyPlan rows cols angles (traps i) (colors i)).encode := by
    let w := tup [header,unary i.val]
    have hS (j : Fin 5) : slot j w = a j := by
      change param j (field 0 w) = _
      rw [show field 0 w = header from hF 0 ![header,unary i.val]]
      exact hP j a
    have hIndex : index w = unary i.val := hF 1 ![header,unary i.val]
    have hAddress : address (index w) = encNat i.val ++ encNat 1 := by
      simp [hIndex,address,StringTransducers.rewriteBits,encNat,unary,List.append_assoc]
    have hReadWord (j : Fin 5) (b : Qubits n) (h : a j = List.ofFn b) : bit j w = [b i] := by
      dsimp only [bit]
      rw [hAddress,hS j,h,List.append_assoc,hr]
      simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Nat.add_zero]
      have hi : i.val < (List.ofFn b).length := by simp
      rw [List.getD_eq_getElem _ _ hi,List.getElem_ofFn]
    have hC : choice w = RSPCopyShape.colorBits (if traps i then some (colors i) else none) := by
      dsimp only [choice]
      rw [hReadWord 3 traps rfl,hReadWord 4 colors rfl,hc _ (by simp)]
      cases traps i <;> cases colors i <;> rfl
    change selfDelim (tup [tup [tup [choice w,slot 0 w],slot 1 w],slot 2 w]) = _
    rw [hC,hS 0,hS 1,hS 2]
    rfl
  change f (tup [header,unary n]) = _
  rw [hs]
  have hIndices : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
      rfl
  rw [hIndices,List.flatMap_map]
  change ((List.finRange n).flatMap fun i => record (tup [header,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hCell i)]
  simp only [mbqcPrivateCopyPlans,tup,List.ofFn_eq_map,List.flatMap_map]

/-- The finite-tape setup for one cut-and-choose run. The two private
inputs are disjoint fair words for the priorities and the colors. -/
theorem mbqcPrivateCopyPlansFromTape_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n k width rows cols : ℕ) (hk : k ≤ n) (angles : List (ZMod 8))
      (priorityBits : Qubits (n*width)) (colorBits : Qubits n),
      let π := priorityOrder (priorityTapeEquiv n width priorityBits)
      f (tup [unary n,unary k,unary width,unary rows,unary cols,mbqcAnglesWord angles,List.ofFn priorityBits,List.ofFn colorBits]) =
        tup ((mbqcPrivateCopyPlans rows cols angles (permutationSelection hk π).val colorBits).map MBQCCopyPlan.encode) := by
  obtain ⟨shuffle,hShuffle,hs⟩ := priorityShuffleFromTape_polytime
  obtain ⟨select,hSelect,ht⟩ := permutationSelectionWord_polytime
  obtain ⟨plans,hPlans,hp⟩ := mbqcPrivateCopyPlans_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let priorityPacket (w : Str) := tup [field 6 w,zero w,field 2 w]
  have hPriority : PolyTimeComputable priorityPacket := by
    apply tuple_polytime [field 6,zero,field 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 6
    · exact hZero
    · exact hField 2
  let ranks (w : Str) := shuffle (tup [priorityPacket w,field 0 w])
  have hRanks : PolyTimeComputable ranks := hShuffle.comp (hPriority.tup2 (hField 0))
  let traps (w : Str) := select (tup [field 1 w,ranks w])
  have hTraps : PolyTimeComputable traps := hSelect.comp ((hField 1).tup2 hRanks)
  let run (w : Str) := tup [field 3 w,field 4 w,field 5 w,traps w,field 7 w]
  have hRun : PolyTimeComputable run := by
    apply tuple_polytime [field 3,field 4,field 5,traps,field 7]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hField 3
    · exact hField 4
    · exact hField 5
    · exact hTraps
    · exact hField 7
  refine ⟨fun w => plans (tup [run w,field 0 w]),hPlans.comp (hRun.tup2 (hField 0)),?_⟩
  intro n k width rows cols hk angles priorityBits colorBits π
  let a : Fin 8 → Str := ![unary n,unary k,unary width,unary rows,unary cols,mbqcAnglesWord angles,List.ofFn priorityBits,List.ofFn colorBits]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hP : priorityPacket w = tup [List.ofFn priorityBits,unary 0,unary width] := by
    dsimp only [priorityPacket]
    rw [hA 6,hA 2,show zero w = unary 0 by simp [zero,StringTransducers.rewriteBits]]
    rfl
  have hR : ranks w = tup (List.ofFn fun i => unary (π i).val) := by
    dsimp only [ranks]
    rw [hP,hA 0]
    exact hs n width priorityBits
  have hT : traps w = List.ofFn (permutationSelection hk π).val := by
    dsimp only [traps]
    rw [hA 1,hR]
    exact ht n k hk π
  change plans (tup [run w,field 0 w]) = _
  dsimp only [run]
  rw [hA 3,hA 4,hA 5,hT,hA 7,hA 0]
  exact hp n rows cols angles (permutationSelection hk π).val colorBits

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCompiledPlan


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

def RealCopyBrickworkAction.angleColumn {rows : ℕ} : RealCopyBrickworkAction rows → Option (Fin rows → ZMod 8)
  | .horizontal a => some a
  | .vertical _ => none

def brickworkAngleColumns {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) : List (Fin rows → ZMod 8) :=
  (realCopyBrickworkActions h strips).filterMap RealCopyBrickworkAction.angleColumn

@[simp] theorem brickworkAngleColumns_length {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) :
    (brickworkAngleColumns h strips).length = 8*strips.length := by
  induction strips with
  | nil => rfl
  | cons s ss ih =>
    change (List.filterMap RealCopyBrickworkAction.angleColumn
      ((realCopyStripActions h false s.even ++ realCopyStripActions h true s.odd) ++ realCopyBrickworkActions h ss)).length = _
    simp only [List.filterMap_append,List.length_append,List.length_cons,realCopyStripActions,
      List.filterMap_cons,RealCopyBrickworkAction.angleColumn,List.filterMap_nil,List.length_nil,brickworkAngleColumns] at ih ⊢
    omega

private theorem cvqcPrivate3_angleBank_length {rows : ℕ} (columns : List (Fin rows → ZMod 8)) :
    (columns.flatMap List.ofFn).length = columns.length*rows := by
  induction columns with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem cvqcPrivate3_angleBank_at {rows : ℕ} (columns : List (Fin rows → ZMod 8))
    (c : ℕ) (hc : c < columns.length) (r : Fin rows) :
    (columns.flatMap List.ofFn)[c*rows+r.val]? = some (columns[c] r) := by
  induction columns generalizing c with
  | nil => simp at hc
  | cons h tail ih =>
    cases c with
    | zero =>
      have hr : r.val < (List.ofFn h).length := by simp
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add]
      rw [List.getElem?_append_left hr,List.getElem?_eq_getElem hr,List.getElem_ofFn]
      rfl
    | succ c =>
      have ht : c < tail.length := by simpa using hc
      have hOff : (List.ofFn h).length ≤ (c+1)*rows+r.val := by rw [List.length_ofFn,Nat.succ_mul]; omega
      simp only [List.flatMap_cons]
      rw [List.getElem?_append_right hOff,List.length_ofFn,show (c+1)*rows+r.val-rows = c*rows+r.val by rw [Nat.succ_mul]; omega]
      exact ih c ht

/-- Serialize the compiled brickwork angles in the same column-major
order as the source preparation and masked key table. The terminal
column reserves a zero entry on each row and sends its own pad command. -/
def brickworkMBQCAngles {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) : List (ZMod 8) :=
  (brickworkAngleColumns h strips).flatMap List.ofFn ++ List.replicate rows 0

theorem brickworkMBQCAngles_length {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) :
    (brickworkMBQCAngles h strips).length = rows*(8*strips.length+1) := by
  simp only [brickworkMBQCAngles,List.length_append,cvqcPrivate3_angleBank_length,brickworkAngleColumns_length,List.length_replicate]
  rw [Nat.mul_succ,Nat.mul_comm rows (8*strips.length)]

theorem brickworkMBQCAngles_at {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows))
    (c : ℕ) (hc : c < (brickworkAngleColumns h strips).length) (r : Fin rows) :
    (brickworkMBQCAngles h strips).getD (c*rows+r.val) 0 = (brickworkAngleColumns h strips)[c] r := by
  have hAt := cvqcPrivate3_angleBank_at (brickworkAngleColumns h strips) c hc r
  obtain ⟨hI,_⟩ := List.getElem?_eq_some_iff.mp hAt
  have hSome : (brickworkMBQCAngles h strips)[c*rows+r.val]? = some ((brickworkAngleColumns h strips)[c] r) := by
    rw [brickworkMBQCAngles,List.getElem?_append_left hI,hAt]
  rw [List.getD_eq_getElem?_getD,hSome]
  rfl

def compiledMBQCCopyPlan {n : ℕ} (c : Layered n) (slots : ℕ) (color : Option Bool) : MBQCCopyPlan :=
  let ss := brickworkFixedStrips c slots
  ⟨⟨n+2,8*ss.length+1,color⟩,brickworkMBQCAngles (by omega) ss⟩

theorem compiledMBQCCopyPlan_valid {n : ℕ} (c : Layered n) (slots : ℕ) (color : Option Bool) :
    (compiledMBQCCopyPlan c slots color).Valid := by
  intro _
  exact brickworkMBQCAngles_length _ _

theorem compiledMBQCCopyPlan_publicGeometry {n : ℕ} (c : Layered n) (slots : ℕ) (color : Option Bool)
    (h : (brickworkCompiledStrips c).length ≤ slots) :
    (compiledMBQCCopyPlan c slots color).shape.rows = n+2 ∧ (compiledMBQCCopyPlan c slots color).shape.columns = 8*slots+1 := by
  exact ⟨rfl,by simp only [compiledMBQCCopyPlan,brickworkFixedStrips_length c slots h]⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCLayouts


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

abbrev MBQCDimensions := ℕ × ℕ

namespace MBQCDimensions

def code (d : MBQCDimensions) : Str := input (![d.1,d.2] : Fin 2 → ℕ)

def vertices (d : MBQCDimensions) : ℕ := d.2*d.1

def edgeRounds (d : MBQCDimensions) : ℕ := (brickworkEdges d.1 d.2).length

def terminalRounds (d : MBQCDimensions) : ℕ := if 0 < d.2 then d.1 else 0

def coreWidth (d : MBQCDimensions) : ℕ := MBQCQuantumGrid.width d.1 d.2

end MBQCDimensions

/-- Place each copy in the next vertex block, mask block, and consecutive
public rounds, after the original source and tag phase. -/
def mbqcCopyLayouts (firstVertex firstMask firstRound : ℕ) : List MBQCDimensions → List MBQCCopyLayout
  | [] => []
  | d :: ds => ⟨d.1,d.2,firstVertex,firstMask,firstRound⟩ ::
      mbqcCopyLayouts (firstVertex+d.vertices) (firstMask+d.vertices) (firstRound+d.edgeRounds) ds

theorem mbqcCopyLayouts_length (v m r : ℕ) (ds : List MBQCDimensions) :
    (mbqcCopyLayouts v m r ds).length = ds.length := by
  induction ds generalizing v m r with
  | nil => rfl
  | cons d ds ih => simp [mbqcCopyLayouts,ih]

/-- Exact amount of each preceding public block at the selected copy's
entry in the ordered list. -/
theorem mbqcCopyLayouts_at (v m r : ℕ) (ds : List MBQCDimensions) (i : ℕ) (hi : i < ds.length) :
    (mbqcCopyLayouts v m r ds)[i]'(by simpa only [mbqcCopyLayouts_length] using hi) =
      ⟨ds[i].1,ds[i].2,v + ((ds.take i).map MBQCDimensions.vertices).sum,
        m + ((ds.take i).map MBQCDimensions.vertices).sum,
        r + ((ds.take i).map MBQCDimensions.edgeRounds).sum⟩ := by
  induction ds generalizing v m r i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [mbqcCopyLayouts]
    | succ i =>
      have hi' : i < ds.length := Nat.lt_of_succ_lt_succ hi
      simp only [mbqcCopyLayouts,List.getElem_cons_succ,List.take_succ_cons,List.map_cons,List.sum_cons]
      rw [ih _ _ _ _ hi']
      simp only [Nat.add_assoc]

theorem mbqcSourceModes_width (copies : List HNTest.RSPCopyShape) :
    (HNTest.rspCopyModes copies).length =
      ((copies.map fun p => (p.rows,p.columns)).map MBQCDimensions.vertices).sum := by
  rw [HNTest.rspCopyModes_length,List.map_map]
  simp only [MBQCDimensions.vertices,Function.comp_def,Nat.mul_comm]

private theorem cvqcPrivate4_sumCopySizes_polytime {f : (Fin 2 → ℕ) → ℕ} (hF : HasProgram f)
    (size : MBQCDimensions → ℕ) (hSize : ∀ d, f ![d.1,d.2] = size d) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ ds : List MBQCDimensions,
      g (tup (ds.map MBQCDimensions.code)) = unary ((ds.map size).sum) := by
  obtain ⟨body,hBody,h⟩ := hF
  obtain ⟨g,hg,hs⟩ := StackMachineComposition.TupleMap.map_polytime hBody
  refine ⟨g,hg,fun ds => ?_⟩
  rw [hs,List.flatMap_map]
  have hRow (d : MBQCDimensions) : body d.code = unary (size d) := (h ![d.1,d.2]).trans (congrArg unary (hSize d))
  simp only [hRow]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,ih]
    exact (List.replicate_add _ _ true).symm

/-- Public graph geometry gives exact polynomial-time total resource
counts for the different phases of the complete preparation sweep. -/
theorem mbqcCopyTotals_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ds : List MBQCDimensions, f (tup (ds.map MBQCDimensions.code)) =
      tup [unary ((ds.map MBQCDimensions.vertices).sum),unary ((ds.map MBQCDimensions.edgeRounds).sum),
        unary ((ds.map MBQCDimensions.terminalRounds).sum),unary ((ds.map MBQCDimensions.coreWidth).sum)] := by
  obtain ⟨vertices,hVertices,hv⟩ := cvqcPrivate4_sumCopySizes_polytime (mul (argument 1) (argument 0)) MBQCDimensions.vertices (fun _ => rfl)
  obtain ⟨edges,hEdges,he⟩ := cvqcPrivate4_sumCopySizes_polytime brickworkEdgeCount_program MBQCDimensions.edgeRounds (fun _ => rfl)
  obtain ⟨term,hTerm,ht⟩ := cvqcPrivate4_sumCopySizes_polytime (ifLt (constant 0) (argument 1) (argument 0) (constant 0))
    MBQCDimensions.terminalRounds (fun _ => rfl)
  obtain ⟨width,hWidth,hw⟩ := cvqcPrivate4_sumCopySizes_polytime affineMBQCWidth_program MBQCDimensions.coreWidth (fun _ => rfl)
  refine ⟨fun w => tup [vertices w,edges w,term w,width w],tuple_polytime [vertices,edges,term,width] ?_,?_⟩
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hVertices
    · exact hEdges
    · exact hTerm
    · exact hWidth
  · intro ds
    dsimp only
    rw [hv,he,ht,hw]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCVerifierPlans


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

def MBQCCopyPlan.dimensions (p : MBQCCopyPlan) : MBQCDimensions := (p.shape.rows,p.shape.columns)

def mbqcVerifierCopies (v m start : ℕ) (plans : List MBQCCopyPlan) : List MBQCVerifierCopy :=
  List.ofFn fun i : Fin plans.length =>
    let plan := plans[i]
    let earlier := (plans.take i.val).map MBQCCopyPlan.dimensions
    let area := (earlier.map MBQCDimensions.vertices).sum
    let spent := (earlier.map MBQCDimensions.edgeRounds).sum
    ⟨⟨plan.shape.rows,plan.shape.columns,v+area,m+area,start+spent⟩,plan.choice⟩

@[simp] theorem mbqcVerifierCopies_length (v m start : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies v m start plans).length = plans.length := by simp [mbqcVerifierCopies]

theorem mbqcVerifierCopies_at (v m start : ℕ) (plans : List MBQCCopyPlan) (i : ℕ) (hi : i < plans.length) :
    let p := plans[i]
    let earlier := (plans.take i).map MBQCCopyPlan.dimensions
    let area := (earlier.map MBQCDimensions.vertices).sum
    let spent := (earlier.map MBQCDimensions.edgeRounds).sum
    (mbqcVerifierCopies v m start plans)[i]'(by simpa only [mbqcVerifierCopies_length] using hi) =
      ⟨⟨p.shape.rows,p.shape.columns,v+area,m+area,start+spent⟩,p.choice⟩ := by
  simp only [mbqcVerifierCopies,List.getElem_ofFn]
  rfl

private theorem cvqcPrivate5_copyPlanHeader_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ p : MBQCCopyPlan, f p.encode = tup [p.dimensions.code,[p.choice.isReal]] := by
  choose part hPart hP using (fun j : Fin 2 => tupField_polytime j)
  let shape := part 0
  let inner := part 0 ∘ shape
  let rows := part 1 ∘ inner
  let cols := part 1 ∘ shape
  let color := part 0 ∘ inner
  have hInner : PolyTimeComputable inner := (hPart 0).comp (hPart 0)
  have hRows : PolyTimeComputable rows := (hPart 1).comp hInner
  have hCols : PolyTimeComputable cols := (hPart 1).comp (hPart 0)
  have hColor : PolyTimeComputable color := (hPart 0).comp hInner
  let flag (w : Str) := [!(w.getD 0 false)]
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 2 flag
  refine ⟨fun w => tup [tup [rows w,cols w],bit (color w)],(hRows.tup2 hCols).tup2 (hBit.comp hColor),?_⟩
  intro p
  let w := p.encode
  let shapeHead := tup [RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  let angle := tup (p.angles.map fun a => List.ofFn (MBQCPadWord.phaseBits a))
  have hShape : shape w = p.shape.encode := hP 0 ![p.shape.encode,angle]
  have hInnerEq : inner w = shapeHead := by
    change part 0 (shape w) = _
    rw [hShape]
    exact hP 0 ![shapeHead,unary p.shape.columns]
  have hRow : rows w = unary p.shape.rows := by
    change part 1 (inner w) = _
    rw [hInnerEq]
    exact hP 1 ![RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  have hCol : cols w = unary p.shape.columns := by
    change part 1 (shape w) = _
    rw [hShape]
    exact hP 1 ![shapeHead,unary p.shape.columns]
  have hColorEq : color w = RSPCopyShape.colorBits p.shape.trapColor := by
    change part 0 (inner w) = _
    rw [hInnerEq]
    exact hP 0 ![RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
  change tup [tup [rows w,cols w],bit (color w)] = _
  rw [hRow,hCol,hColorEq,hb _ (by cases p.shape.trapColor <;> rfl)]
  cases h : p.shape.trapColor <;> simp [flag,MBQCCopyPlan.dimensions,MBQCDimensions.code,RSPCopyShape.colorBits,
    MBQCCopyPlan.choice,MBQCCopyChoice.isReal,h] <;> rfl

private theorem cvqcPrivate5_copyPlanHeaders_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCCopyPlan, f (tup (plans.map MBQCCopyPlan.encode)) =
      tup (plans.map fun p => tup [p.dimensions.code,[p.choice.isReal]]) := by
  obtain ⟨header,hHeader,hh⟩ := cvqcPrivate5_copyPlanHeader_polytime
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hHeader)
  refine ⟨f,hf,fun plans => ?_⟩
  rw [h,List.flatMap_map]
  simp only [Function.comp_apply,hh]
  simp only [tup,List.flatMap_map]

private theorem cvqcPrivate5_copyHeaderDimensions_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCCopyPlan,
      f (tup (plans.map fun p => tup [p.dimensions.code,[p.choice.isReal]])) =
        tup (plans.map fun p => p.dimensions.code) := by
  obtain ⟨head,hHead,hh⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hHead)
  refine ⟨f,hf,fun plans => ?_⟩
  rw [h,List.flatMap_map]
  have he (p : MBQCCopyPlan) : head (tup [p.dimensions.code,[p.choice.isReal]]) = p.dimensions.code :=
    hh ![p.dimensions.code,[p.choice.isReal]]
  simp only [Function.comp_apply,he]
  simp only [tup,List.flatMap_map]

/-- Generate the private verifier's copy table from its preparation plans.
Each row carries the exact retained vertex, mask, and transcript offsets. -/
theorem mbqcVerifierCopies_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (v m start : ℕ) (plans : List MBQCCopyPlan),
      f (tup [unary v,unary m,unary start,tup (plans.map MBQCCopyPlan.encode)]) =
        tup ((mbqcVerifierCopies v m start plans).map MBQCVerifierCopy.code) := by
  obtain ⟨clean,hClean,hc⟩ := cvqcPrivate5_copyPlanHeaders_polytime
  obtain ⟨dims,hDims,hd⟩ := cvqcPrivate5_copyHeaderDimensions_polytime
  obtain ⟨first,hFirst,hf⟩ := tuplePrefix_polytime
  obtain ⟨counts,hCounts,hct⟩ := mbqcCopyTotals_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose base hBase hB using (fun j : Fin 4 => tupField_polytime j)
  let context (j : Fin 4) := base j ∘ field 0
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hBase j).comp (hField 0)
  let takeEarlier (w : Str) := first (tup [context 3 w,field 1 w])
  have hEarlier : PolyTimeComputable takeEarlier := hFirst.comp ((hContext 3).tup2 (hField 1))
  let earlier := counts ∘ dims ∘ takeEarlier
  have hEarlierCounts : PolyTimeComputable earlier := hCounts.comp (hDims.comp hEarlier)
  let spent (j : Fin 4) := base j ∘ earlier
  have hSpent (j : Fin 4) : PolyTimeComputable (spent j) := (hBase j).comp hEarlierCounts
  let item (w : Str) := lookup (tup [field 1 w,context 3 w])
  have hItem : PolyTimeComputable item := hLookup.comp ((hField 1).tup2 (hContext 3))
  let record (j : Fin 2) := field j ∘ item
  have hRecord (j : Fin 2) : PolyTimeComputable (record j) := (hField j).comp hItem
  let offset (baseField spentField : Fin 4) (w : Str) := selfDelim (context baseField w ++ spent spentField w)
  have hOffset (baseField spentField : Fin 4) : PolyTimeComputable (offset baseField spentField) :=
    StringTransducers.selfDelim_polytime.comp ((hContext baseField).append (hSpent spentField))
  let parameters (w : Str) := record 0 w ++ offset 0 0 w ++ offset 1 0 w ++ offset 2 1 w
  have hParameters : PolyTimeComputable parameters := (((hRecord 0).append (hOffset 0 0)).append (hOffset 1 0)).append (hOffset 2 1)
  let job (w : Str) := selfDelim (tup [parameters w,record 1 w])
  have hJob : PolyTimeComputable job := StringTransducers.selfDelim_polytime.comp (hParameters.tup2 (hRecord 1))
  obtain ⟨emit,hEmit,he⟩ := NativeTemplateStream.indexedRows_polytime hJob
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨card,hCard,hn⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  let packed (w : Str) := tup [base 0 w,base 1 w,base 2 w,clean (base 3 w)]
  have hPacked : PolyTimeComputable packed := by
    apply tuple_polytime [base 0,base 1,base 2,clean ∘ base 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hBase 0
    · exact hBase 1
    · exact hBase 2
    · exact hClean.comp (hBase 3)
  let reset (w : Str) := tup [packed w,card (base 3 w)]
  have hReset : PolyTimeComputable reset := hPacked.tup2 (hCard.comp (hBase 3))
  refine ⟨emit ∘ reset,hEmit.comp hReset,?_⟩
  intro v m start plans
  let args : Fin 4 → Str := ![unary v,unary m,unary start,tup (plans.map MBQCCopyPlan.encode)]
  let w := tup (List.ofFn args)
  let words := plans.map fun p => tup [p.dimensions.code,[p.choice.isReal]]
  let head := tup [unary v,unary m,unary start,tup words]
  have hA (j : Fin 4) : base j w = args j := hB j args
  have hPackedEq : packed w = head := by
    dsimp only [packed]
    rw [hA 0,hA 1,hA 2,hA 3]
    change tup [unary v,unary m,unary start,clean (tup (plans.map MBQCCopyPlan.encode))] = _
    rw [hc]
  have hCardEq (xs : List Str) : card (tup xs) = unary xs.length := by
    rw [hn]
    induction xs with
    | nil => rfl
    | cons s xs ih => simp [one,StringTransducers.rewriteBits,unary,List.replicate_succ,ih]
  have hN : card (base 3 w) = unary plans.length := by
    rw [hA 3]
    change card (tup (plans.map MBQCCopyPlan.encode)) = _
    rw [hCardEq,List.length_map]
  have hRow (i : ℕ) (hi : i < plans.length) : job (tup [head,unary i]) =
      selfDelim ((mbqcVerifierCopies v m start plans).getD i ⟨⟨0,0,0,0,0⟩,.trap false⟩).code := by
    let vertex := plans[i]
    let u := tup [head,unary i]
    let before := (plans.take i).map MBQCCopyPlan.dimensions
    let k := (before.map MBQCDimensions.vertices).sum
    let r := (before.map MBQCDimensions.edgeRounds).sum
    have hHead : field 0 u = head := hF 0 ![head,unary i]
    have hI : field 1 u = unary i := hF 1 ![head,unary i]
    have hContext' (j : Fin 4) : context j u = (![unary v,unary m,unary start,tup words] : Fin 4 → Str) j := by
      change base j (field 0 u) = _
      rw [hHead]
      exact hB j ![unary v,unary m,unary start,tup words]
    have hWords : context 3 u = tup words := hContext' 3
    have hLen : i < words.length := by simpa only [words,List.length_map] using hi
    have hItemEq : item u = tup [vertex.dimensions.code,[vertex.choice.isReal]] := by
      dsimp only [item]
      rw [hI,hWords,hl _ _ hLen]
      change (plans.map (fun p => tup [p.dimensions.code,[p.choice.isReal]]))[i] = _
      rw [List.getElem_map]
    have hRecordEq (j : Fin 2) : record j u = (![vertex.dimensions.code,[vertex.choice.isReal]] : Fin 2 → Str) j := by
      change field j (item u) = _
      rw [hItemEq]
      exact hF j ![vertex.dimensions.code,[vertex.choice.isReal]]
    have hBefore : takeEarlier u = tup ((plans.take i).map fun p => tup [p.dimensions.code,[p.choice.isReal]]) := by
      dsimp only [takeEarlier]
      rw [hI,hWords,hf _ _ hLen.le]
      change tup ((plans.map (fun p => tup [p.dimensions.code,[p.choice.isReal]])).take i) = _
      rw [← List.map_take]
    have hTotals : earlier u = tup [unary k,unary r,unary ((before.map MBQCDimensions.terminalRounds).sum),
        unary ((before.map MBQCDimensions.coreWidth).sum)] := by
      change counts (dims (takeEarlier u)) = _
      rw [hBefore,hd _]
      simpa only [k,r,before,List.map_map,Function.comp_def] using hct before
    have hSpentEq (j : Fin 4) : spent j u = (![unary k,unary r,unary ((before.map MBQCDimensions.terminalRounds).sum),
        unary ((before.map MBQCDimensions.coreWidth).sum)] : Fin 4 → Str) j := by
      change base j (earlier u) = _
      rw [hTotals]
      exact hB j ![unary k,unary r,unary ((before.map MBQCDimensions.terminalRounds).sum),unary ((before.map MBQCDimensions.coreWidth).sum)]
    have hi' : i < (mbqcVerifierCopies v m start plans).length := by simpa only [mbqcVerifierCopies_length] using hi
    change selfDelim (tup [parameters u,record 1 u]) = _
    rw [List.getD_eq_getElem _ _ hi']
    have hp : parameters u = input (![vertex.shape.rows,vertex.shape.columns,v+k,m+k,start+r] : Fin 5 → ℕ) := by
      dsimp only [parameters,offset]
      rw [hRecordEq 0,hContext' 0,hContext' 1,hContext' 2,hSpentEq 0,hSpentEq 1]
      change vertex.dimensions.code ++ selfDelim (unary v ++ unary k) ++ selfDelim (unary m ++ unary k) ++
        selfDelim (unary start ++ unary r) = _
      have un (a b : ℕ) : unary a ++ unary b = unary (a+b) := (List.replicate_add a b true).symm
      rw [un,un,un]
      simp [MBQCCopyPlan.dimensions,MBQCDimensions.code,input,tup,List.append_assoc]
    rw [hp,show record 1 u = [vertex.choice.isReal] from hRecordEq 1]
    rw [mbqcVerifierCopies_at _ _ _ _ _ hi]
    rfl
  change emit (tup [packed w,card (base 3 w)]) = _
  rw [hPackedEq,hN,he]
  rw [List.flatMap_congr (fun i hi => hRow i (List.mem_range.mp hi))]
  let copies := mbqcVerifierCopies v m start plans
  let fallback : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hList : (List.range plans.length).map (fun i => (copies.getD i fallback).code) = copies.map MBQCVerifierCopy.code := by
    apply List.ext_getElem
    · simp [copies]
    · intro i _ hi
      have hFit : i < copies.length := by simpa only [List.length_map] using hi
      rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getD_eq_getElem _ _ hFit]
  calc
    _ = tup ((List.range plans.length).map (fun i => (copies.getD i fallback).code)) := by simp only [tup,List.flatMap_map,copies,fallback]
    _ = _ := congrArg tup hList

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts


set_option autoImplicit false

namespace QSampVerif

def mbqcPlanVertices (plans : List MBQCCopyPlan) : ℕ :=
  ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices).sum

def mbqcPlanEdgeRounds (plans : List MBQCCopyPlan) : ℕ :=
  ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds).sum

theorem mbqcVerifierCopies_at_zero (start : ℕ) (plans : List MBQCCopyPlan)
    (i : Fin (mbqcVerifierCopies 0 0 start plans).length) :
    let j : Fin plans.length := ⟨i.val,by simpa only [mbqcVerifierCopies_length] using i.isLt⟩
    let p := plans[j]
    let area := mbqcPlanVertices (plans.take i.val)
    (mbqcVerifierCopies 0 0 start plans)[i] =
      ⟨⟨p.shape.rows,p.shape.columns,area,area,start+mbqcPlanEdgeRounds (plans.take i.val)⟩,p.choice⟩ := by
  dsimp only
  have hi : i.val < plans.length := by simpa only [mbqcVerifierCopies_length] using i.isLt
  change (mbqcVerifierCopies 0 0 start plans)[i.val] = _
  rw [mbqcVerifierCopies_at 0 0 start plans i.val hi]
  simp only [Nat.zero_add]
  rfl

theorem mbqcVerifierCopies_orderedRounds (v m start : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies v m start plans).map MBQCVerifierCopy.rounds =
      (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds := by
  apply List.ext_getElem
  · simp
  · intro i hLeft _
    have hi : i < plans.length := by simpa only [List.length_map,mbqcVerifierCopies_length] using hLeft
    simp only [List.getElem_map]
    rw [mbqcVerifierCopies_at _ _ _ _ _ hi]
    rfl

private theorem cvqcPrivate6_sum_take_succ_le {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs.take i).sum + xs[i] ≤ xs.sum := by
  rw [← show (xs.take (i+1)).sum = (xs.take i).sum + xs[i] by
    rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton]]
  conv_rhs => rw [← List.take_append_drop (i+1) xs]
  rw [List.sum_append]
  omega

theorem mbqcVerifierCopies_bounded (start : ℕ) (plans : List MBQCCopyPlan)
    (p : MBQCVerifierCopy) (hp : p ∈ mbqcVerifierCopies 0 0 start plans) :
    p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ mbqcPlanVertices plans ∧
      p.layout.firstRound+p.rounds ≤ start+mbqcPlanEdgeRounds plans := by
  obtain ⟨i,hi,hp'⟩ := List.mem_iff_getElem.mp hp
  subst p
  let ix : Fin (mbqcVerifierCopies 0 0 start plans).length := ⟨i,hi⟩
  have hi' : i < plans.length := by simpa only [mbqcVerifierCopies_length] using hi
  have hAt : (mbqcVerifierCopies 0 0 start plans)[i] =
      ⟨⟨plans[i].shape.rows,plans[i].shape.columns,mbqcPlanVertices (plans.take i),mbqcPlanVertices (plans.take i),
        start+mbqcPlanEdgeRounds (plans.take i)⟩,plans[i].choice⟩ := mbqcVerifierCopies_at_zero start plans ix
  rw [hAt]
  constructor
  · let sizes := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices
    have hs : i < sizes.length := by simpa only [sizes,List.length_map] using hi'
    change mbqcPlanVertices (plans.take i) + plans[i].dimensions.vertices ≤ mbqcPlanVertices plans
    simpa only [ix,sizes,mbqcPlanVertices,List.getElem_map, List.map_take] using (cvqcPrivate6_sum_take_succ_le hs)
  · let sizes := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds
    have hs : i < sizes.length := by simpa only [sizes,List.length_map] using hi'
    have h := cvqcPrivate6_sum_take_succ_le hs
    have h' : mbqcPlanEdgeRounds (plans.take i) + MBQCDimensions.edgeRounds plans[i].dimensions ≤ mbqcPlanEdgeRounds plans := by
      simpa only [sizes,mbqcPlanEdgeRounds,List.map_take,List.getElem_map] using h
    change start + mbqcPlanEdgeRounds (plans.take i) + MBQCDimensions.edgeRounds plans[i].dimensions ≤ _
    omega

theorem mbqcVerifierCopies_modes (start : ℕ) (plans : List MBQCCopyPlan)
    (hPlan : ∀ q ∈ plans, q.Valid) (p : MBQCVerifierCopy) (hp : p ∈ mbqcVerifierCopies 0 0 start plans)
    (r : ℕ) (hR : r < p.layout.rows) (c : ℕ) (hC : c < p.layout.columns) :
    ∃ h : MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex < (mbqcPlanModeTable plans).length,
        (mbqcPlanModeTable plans)[MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex] =
          List.ofFn (p.choice.mode r c).bits := by
  obtain ⟨i,hi,hp'⟩ := List.mem_iff_getElem.mp hp
  subst p
  let ix : Fin (mbqcVerifierCopies 0 0 start plans).length := ⟨i,hi⟩
  let p := (mbqcVerifierCopies 0 0 start plans)[ix]
  let j : Fin plans.length := ⟨i,by simpa only [mbqcVerifierCopies_length] using hi⟩
  have hEq := mbqcVerifierCopies_at_zero start plans ix
  change r < p.layout.rows at hR
  change c < p.layout.columns at hC
  rw [show p = _ from hEq] at hR hC
  have h := mbqcPlanModeTable_at plans hPlan j r c hR hC
  have hIndex : MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex =
      ((plans.take i).map MBQCCopyPlan.vertexCount).sum+c*plans[j].shape.rows+r := by
    dsimp only [p]
    rw [hEq]
    simp only [MBQCCopyLayout.vertexIndex,mbqcPlanVertices,List.map_map,Function.comp_def]
    rfl
  change ∃ h : MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex < (mbqcPlanModeTable plans).length,
    (mbqcPlanModeTable plans)[MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex] = List.ofFn (p.choice.mode r c).bits
  rw [hIndex,show p.choice = plans[j].choice by dsimp only [p]; rw [hEq]]
  exact List.getElem?_eq_some_iff.mp h

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyReveal


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def mbqcRealMask (plans : List MBQCCopyPlan) : Str := plans.map (fun p => p.choice.isReal)

def mbqcRealPositions (plans : List MBQCCopyPlan) : List ℕ :=
  (List.range plans.length).filter (fun i => (mbqcRealMask plans).getD i false)

/-- Each run supplies its first requested number of real outputs in
increasing copy order, which fixes the assignment to distillation leaves. -/
def mbqcRunReveal (needed : ℕ) (plans : List MBQCCopyPlan) : Str :=
  tup [mbqcRealMask plans,tup (((mbqcRealPositions plans).take needed).map unary)]

private theorem cvqcPrivate7_mbqcRealMask_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCCopyPlan, f (tup (plans.map MBQCCopyPlan.encode)) = mbqcRealMask plans := by
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let color := field 0 ∘ field 0 ∘ field 0
  have hColor : PolyTimeComputable color := ((hField 0).comp (hField 0)).comp (hField 0)
  obtain ⟨real,hReal,hr⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [!(w.getD 0 false)])
  obtain ⟨f,hf,hs⟩ := StackMachineComposition.TupleMap.map_polytime (hReal.comp hColor)
  refine ⟨f,hf,?_⟩
  intro plans
  have hCell (p : MBQCCopyPlan) : real (color p.encode) = [p.choice.isReal] := by
    let shape := p.shape.encode
    let angle := tup (p.angles.map fun a => List.ofFn (MBQCPadWord.phaseBits a))
    let first := tup [HNTest.RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows]
    change real (field 0 (field 0 (field 0 (tup [shape,angle])))) = _
    rw [show field 0 (tup [shape,angle]) = shape from hF 0 ![shape,angle],
      show field 0 shape = first from hF 0 ![first,unary p.shape.columns],
      show field 0 first = HNTest.RSPCopyShape.colorBits p.shape.trapColor from
        hF 0 ![HNTest.RSPCopyShape.colorBits p.shape.trapColor,unary p.shape.rows],hr _ (by cases p.shape.trapColor <;> rfl)]
    cases h : p.shape.trapColor <;> simp [MBQCCopyPlan.choice,h,HNTest.RSPCopyShape.colorBits,MBQCCopyChoice.isReal]
  rw [hs,List.flatMap_map]
  simp only [Function.comp_apply,hCell,mbqcRealMask]
  induction plans with
  | nil => rfl
  | cons p rest ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

private theorem cvqcPrivate7_mbqcMarkedPositions_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ mask : Str, f (tup [mask,unary mask.length]) =
      tup (((List.range mask.length).filter (fun i => mask.getD i false)).map unary) := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary ((w.getD 0 false).toNat))
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let address := StringTransducers.rewriteBits [] (false :: encNat 1) (fun b => [b])
  have hAddress : PolyTimeComputable address := StringTransducers.rewriteBits_polytime ..
  let raw (w : Str) := read (address (field 1 w) ++ field 0 w)
  have hRaw : PolyTimeComputable raw := hRead.comp ((hAddress.comp (hField 1)).append (hField 0))
  let pair := StringTransducers.rewriteBits (selfDelim []) [] (fun b => [b]) ∘ selfDelim ∘ selfDelim ∘ field 1
  have hPair : PolyTimeComputable pair := (StringTransducers.rewriteBits_polytime ..).comp
    (StringTransducers.selfDelim_polytime.comp (StringTransducers.selfDelim_polytime.comp (hField 1)))
  let one (w : Str) := pick (tup [bit (raw w),pair w])
  have hOne : PolyTimeComputable one := hPick.comp ((hBit.comp hRaw).tup2 hPair)
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨f,hf,?_⟩
  intro mask
  have hRow (i : ℕ) : one (tup [mask,unary i]) = if mask.getD i false then selfDelim (unary i) else [] := by
    let w := tup [mask,unary i]
    have hi : field 1 w = unary i := hF 1 ![mask,unary i]
    have hw : field 0 w = mask := hF 0 ![mask,unary i]
    have ha : address (field 1 w) = encNat i ++ encNat 1 := by
      rw [hi]
      simp [address,StringTransducers.rewriteBits,encNat,unary,List.append_assoc]
    have hRawEq : raw w = [mask.getD i false] := by
      dsimp only [raw]
      rw [ha,hw,List.append_assoc,hr]
      rfl
    have hPairEq : pair w = tup [[],selfDelim (unary i)] := by
      simp [pair,hi,StringTransducers.rewriteBits,tup]
    change pick (tup [bit (raw w),pair w]) = _
    rw [hRawEq,hb _ (by simp),hPairEq]
    cases h : mask.getD i false
    · exact hp [[],selfDelim (unary i)] 0 (by change 0 < 2; decide)
    · exact hp [[],selfDelim (unary i)] 1 (by change 1 < 2; decide)
  rw [hs,List.flatMap_congr (fun i _ => hRow i)]
  simp only [tup,List.flatMap_map]
  induction List.range mask.length with
  | nil => rfl
  | cons i rest ih =>
    cases h : mask.getD i false <;>
      simp only [List.flatMap_cons,List.filter_cons,h,Bool.false_eq_true,if_false,if_true,List.nil_append,ih]

/-- Send the real-copy mask and the predesignated increasing list of
distillation inputs after the terminal downgrade sweep. -/
theorem mbqcRunReveal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (needed : ℕ) (plans : List MBQCCopyPlan), needed ≤ (mbqcRealPositions plans).length →
      f (tup [unary needed,tup (plans.map MBQCCopyPlan.encode)]) = mbqcRunReveal needed plans := by
  obtain ⟨mask,hMask,hm⟩ := cvqcPrivate7_mbqcRealMask_polytime
  obtain ⟨positions,hPositions,hp⟩ := cvqcPrivate7_mbqcMarkedPositions_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let flags := mask ∘ field 1
  have hFlags : PolyTimeComputable flags := hMask.comp (hField 1)
  let all (w : Str) := positions (tup [flags w,unary (flags w).length])
  have hAll : PolyTimeComputable all := hPositions.comp (hFlags.tup2 (unaryLength_polytime.comp hFlags))
  let selected (w : Str) := take (tup [all w,field 0 w])
  have hSelected : PolyTimeComputable selected := hTake.comp (hAll.tup2 (hField 0))
  refine ⟨fun w => tup [flags w,selected w],hFlags.tup2 hSelected,?_⟩
  intro needed plans hNeed
  let table := tup (plans.map MBQCCopyPlan.encode)
  let w := tup [unary needed,table]
  have hFlags' : flags w = mbqcRealMask plans := by
    change mask (field 1 w) = _
    rw [show field 1 w = table from hF 1 ![unary needed,table]]
    exact hm plans
  have hAll' : all w = tup ((mbqcRealPositions plans).map unary) := by
    dsimp only [all]
    rw [hFlags',hp]
    simp only [mbqcRealPositions,mbqcRealMask,List.length_map]
  have hSelected' : selected w = tup (((mbqcRealPositions plans).take needed).map unary) := by
    dsimp only [selected]
    rw [hAll',show field 0 w = unary needed from hF 0 ![unary needed,table],ht _ _ (by simpa only [List.length_map] using hNeed),
      List.map_take]
  change tup [flags w,selected w] = _
  rw [hFlags',hSelected']
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCOutputAddresses


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeRoundSerializer

/-- Physical data positions for a terminal copy in row order. The base
is the chronological destination bank of the routed Bell interpreter. -/
def mbqcOutputWire {n : ℕ} (base : ℕ) (p : MBQCVerifierCopy) (hColumns : 0 < p.layout.columns)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n) : Fin p.layout.rows ↪ Fin n where
  toFun r := ⟨base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val,by
    have hR := r.isLt
    have hLast : (p.layout.columns-1)*p.layout.rows+p.layout.rows = p.layout.columns*p.layout.rows := by
      rw [← Nat.succ_mul,show (p.layout.columns-1).succ = p.layout.columns by omega]
    omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    apply Fin.ext
    dsimp at hv
    omega

theorem mbqcOutputWire_isDataVertex {n : ℕ} (base : ℕ) (p : MBQCVerifierCopy) (hColumns : 0 < p.layout.columns)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n) (r : Fin p.layout.rows) :
    (mbqcOutputWire base p hColumns hFit r).val =
      base+MBQCCopyLayout.vertexIndex p.layout.rows r.val (p.layout.columns-1) p.layout.firstVertex := by
  change base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val =
    base+(p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val)
  omega

private theorem cvqcPrivate8_sumPrefix_succ_le {xs : List ℕ} {i j : ℕ} (hi : i < xs.length) (hij : i < j) :
    (xs.take i).sum + xs[i] ≤ (xs.take j).sum := by
  have hTake : (xs.take j).take (i+1) = xs.take (i+1) := by
    rw [List.take_take,Nat.min_eq_left (by omega : i+1 ≤ j)]
  have hSum : (xs.take (i+1)).sum = (xs.take i).sum + xs[i] := by
    rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton]
  rw [← hSum,← hTake]
  conv_rhs => rw [← List.take_append_drop (i+1) (xs.take j)]
  rw [List.sum_append]
  omega

/-- Distinct copies have disjoint terminal rows, even when their public
geometries differ and the selected real outputs skip trap copies. -/
theorem mbqcOutputWire_ofIncreasingCopies {n : ℕ} (base start : ℕ) (plans : List MBQCCopyPlan)
    (i j : Fin (mbqcVerifierCopies 0 0 start plans).length) (hij : i.val < j.val)
    (hiCols : 0 < (mbqcVerifierCopies 0 0 start plans)[i].layout.columns)
    (hjCols : 0 < (mbqcVerifierCopies 0 0 start plans)[j].layout.columns)
    (hI : base+(mbqcVerifierCopies 0 0 start plans)[i].layout.firstVertex+
      (mbqcVerifierCopies 0 0 start plans)[i].layout.columns*(mbqcVerifierCopies 0 0 start plans)[i].layout.rows ≤ n)
    (hJ : base+(mbqcVerifierCopies 0 0 start plans)[j].layout.firstVertex+
      (mbqcVerifierCopies 0 0 start plans)[j].layout.columns*(mbqcVerifierCopies 0 0 start plans)[j].layout.rows ≤ n)
    (r : Fin (mbqcVerifierCopies 0 0 start plans)[i].layout.rows) (s : Fin (mbqcVerifierCopies 0 0 start plans)[j].layout.rows) :
    (mbqcOutputWire base (mbqcVerifierCopies 0 0 start plans)[i] hiCols hI r).val <
      (mbqcOutputWire base (mbqcVerifierCopies 0 0 start plans)[j] hjCols hJ s).val := by
  let P := (mbqcVerifierCopies 0 0 start plans)[i]
  let Q := (mbqcVerifierCopies 0 0 start plans)[j]
  have hi : i.val < plans.length := by simpa only [mbqcVerifierCopies_length] using i.isLt
  let counts := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices
  have hFit : i.val < counts.length := by simpa only [counts,List.length_map] using hi
  have hLower : mbqcPlanVertices (plans.take i.val) + plans[i.val].dimensions.vertices ≤
      mbqcPlanVertices (plans.take j.val) := by
    simpa only [counts,mbqcPlanVertices,List.map_take,List.getElem_map] using cvqcPrivate8_sumPrefix_succ_le hFit hij
  have hSep : P.layout.firstVertex+P.layout.columns*P.layout.rows ≤ Q.layout.firstVertex := by
    dsimp only [P,Q]
    rw [mbqcVerifierCopies_at_zero start plans i,mbqcVerifierCopies_at_zero start plans j]
    exact hLower
  have hLast : (P.layout.columns-1)*P.layout.rows+P.layout.rows = P.layout.columns*P.layout.rows := by
    have hColumns : 0 < P.layout.columns := hiCols
    rw [← Nat.succ_mul,show (P.layout.columns-1).succ = P.layout.columns by omega]
  change base+P.layout.firstVertex+(P.layout.columns-1)*P.layout.rows+r.val <
    base+Q.layout.firstVertex+(Q.layout.columns-1)*Q.layout.rows+s.val
  have hR : r.val < P.layout.rows := r.isLt
  omega

/-- Serialize exactly the terminal data wires of one copy. This uses
the final column of the placed schedule and omits its scratch registers. -/
theorem mbqcOutputWireList_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n base : ℕ) (p : MBQCVerifierCopy) (hColumns : 0 < p.layout.columns)
      (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n),
      f (input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ)) =
        wireList (List.ofFn (mbqcOutputWire base p hColumns hFit)) := by
  let Data := {p : ℕ × ℕ × MBQCVerifierCopy // 0 < p.2.2.layout.columns ∧
    p.2.1+p.2.2.layout.firstVertex+p.2.2.layout.columns*p.2.2.layout.rows ≤ p.1}
  let args (d : Data) : Fin 4 → ℕ := ![d.val.2.1,d.val.2.2.layout.firstVertex,d.val.2.2.layout.rows,d.val.2.2.layout.columns]
  let e (d : Data) := mbqcOutputWire d.val.2.1 d.val.2.2 d.property.1 d.property.2
  let width (a : Fin 4 → ℕ) := a 2
  let row (a : Fin 5 → ℕ) := a 0+a 1+(a 3-1)*a 2+a 4
  have hWidth : HasProgram width := argument 2
  have hRow : HasProgram row := add (add (add (argument 0) (argument 1))
    (mul (sub (argument 3) (constant 1)) (argument 2))) (argument 4)
  have hAt (d : Data) (i : Fin (width (args d))) : row (Fin.snoc (args d) i.val) = (e d i).val := by rfl
  obtain ⟨f,hf,hs⟩ := NativeDynamicWireList.wireList_polytime args hWidth e row hRow hAt
  exact ⟨f,hf,fun n base p hColumns hFit => hs ⟨(n,base,p),hColumns,hFit⟩⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCOutputRecords


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeRoundSerializer

/-- Read a consecutive group of entries from a framed bank. -/
theorem framedListSlice_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (keys : List Str) (start count : ℕ), start+count ≤ keys.length →
      f (tup [tup [tup keys,unary start],unary count]) = tup ((keys.drop start).take count) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let words := field 0 ∘ field 0
  let start := field 1 ∘ field 0
  have hWords : PolyTimeComputable words := (hField 0).comp (hField 0)
  have hStart : PolyTimeComputable start := (hField 1).comp (hField 0)
  let row (w : Str) := selfDelim (lookup (tup [start w ++ field 1 w,words w]))
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hLookup.comp ((hStart.append (hField 1)).tup2 hWords))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨f,hf,?_⟩
  intro keys first count hFit
  let bank := tup keys
  let header := tup [bank,unary first]
  let takeKeys := (keys.drop first).take count
  let key (j : ℕ) := takeKeys.getD j []
  have hLen : takeKeys.length = count := by
    simp only [takeKeys,List.length_take,List.length_drop]
    omega
  have hRowEq (j : ℕ) (hj : j < count) : row (tup [header,unary j]) = selfDelim (key j) := by
    let w := tup [header,unary j]
    have h0 : field 0 w = header := hF 0 ![header,unary j]
    have h1 : field 1 w = unary j := hF 1 ![header,unary j]
    have hS : start w = unary first := by
      change field 1 (field 0 w) = _
      rw [h0]
      exact hF 1 ![bank,unary first]
    have hW : words w = bank := by
      change field 0 (field 0 w) = _
      rw [h0]
      exact hF 0 ![bank,unary first]
    change selfDelim (lookup (tup [start w ++ field 1 w,words w])) = _
    rw [hS,h1,hW,show unary first ++ unary j = unary (first+j) from (List.replicate_add first j true).symm]
    rw [show bank = tup keys from rfl,hl _ _ (by omega)]
    have hj' : j < takeKeys.length := hLen ▸ hj
    rw [show key j = takeKeys[j] from List.getD_eq_getElem _ _ hj']
    change selfDelim keys[first+j] = selfDelim ((keys.drop first).take count)[j]
    rw [List.getElem_take,List.getElem_drop]
  rw [hs,List.flatMap_congr (fun j hj => hRowEq j (List.mem_range.mp hj))]
  have hList : (List.range count).map key = takeKeys := by
    apply List.ext_getElem
    · simp [hLen]
    · intro j _ hj
      rw [List.getElem_map,List.getElem_range]
      exact List.getD_eq_getElem _ _ hj
  change ((List.range count).flatMap fun j => selfDelim (key j)) = tup takeKeys
  rw [← hList]
  simp only [tup,List.flatMap_map]

/-- Pair one selected copy's actual terminal wire bank with the private
keys for its terminal rows. Both components retain the same row ordering. -/
theorem mbqcOutputRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (copies : List MBQCVerifierCopy) (i : Fin copies.length) (keys : List Str) (base n : ℕ),
      let p := copies[i]
      let firstKey := mbqcTerminalKeyIndex copies i.val 0
      ∀ (hColumns : 0 < p.layout.columns) (hWires : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n),
        firstKey+p.layout.rows ≤ keys.length →
        f (tup [input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ),unary firstKey,tup keys]) =
          tup [wireList (List.ofFn (mbqcOutputWire base p hColumns hWires)),tup ((keys.drop firstKey).take p.layout.rows)] := by
  obtain ⟨wires,hWires,hw⟩ := mbqcOutputWireList_polytime
  obtain ⟨keys,hKeys,hk⟩ := framedListSlice_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨rows,hRows,hr⟩ := tupField_polytime (2 : Fin 4)
  let wireBank := wires ∘ field 0
  have hWireBank : PolyTimeComputable wireBank := hWires.comp (hField 0)
  let keyInput (w : Str) := tup [tup [field 2 w,field 1 w],rows (field 0 w)]
  have hKeyInput : PolyTimeComputable keyInput := ((hField 2).tup2 (hField 1)).tup2 (hRows.comp (hField 0))
  refine ⟨fun w => tup [wireBank w,keys (keyInput w)],hWireBank.tup2 (hKeys.comp hKeyInput),?_⟩
  intro copies i bank base n p firstKey hColumns hFit hBank
  let d : Fin 4 → ℕ := ![base,p.layout.firstVertex,p.layout.rows,p.layout.columns]
  let a : Fin 3 → Str := ![input d,unary firstKey,tup bank]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hRows' : rows (field 0 w) = unary p.layout.rows := by
    rw [show field 0 w = input d from hA 0]
    exact hr (fun j => unary (d j))
  have hWire : wireBank w = wireList (List.ofFn (mbqcOutputWire base p hColumns hFit)) := by
    change wires (field 0 w) = _
    rw [show field 0 w = input d from hA 0]
    exact hw n base p hColumns hFit
  have hKeys' : keys (keyInput w) = tup ((bank.drop firstKey).take p.layout.rows) := by
    dsimp only [keyInput]
    rw [hRows',hA 2,hA 1]
    exact hk bank firstKey p.layout.rows hBank
  change tup [wireBank w,keys (keyInput w)] = _
  rw [hWire,hKeys']

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCPlacedSchedule


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval

def mbqcVertexCount (copies : List MBQCDimensions) : ℕ := (copies.map MBQCDimensions.vertices).sum

@[simp] theorem mbqcVertexCount_cons (d : MBQCDimensions) (ds : List MBQCDimensions) :
    mbqcVertexCount (d::ds) = d.vertices+mbqcVertexCount ds := rfl

private theorem cvqcPrivate10_placedBounds {n data work : ℕ} (d : MBQCDimensions) (ds : List MBQCDimensions)
    (hData : data+mbqcVertexCount (d::ds) ≤ work) (hWork : work+mbqcVertexCount (d::ds)*7 ≤ n) :
    data+d.vertices ≤ work ∧ work+d.vertices*7 ≤ n ∧
      data+d.vertices+mbqcVertexCount ds ≤ work+d.vertices*7 ∧
      work+d.vertices*7+mbqcVertexCount ds*7 ≤ n := by
  rw [mbqcVertexCount_cons] at hData hWork
  rw [Nat.add_mul] at hWork
  omega

/-- All honest edge sweeps precede the terminal Pauli conversions, with
each pass in copy order. The data bank is contiguous across copies, and
the prover takes the scratch coordinates from a separate public bank. -/
def placedMBQCSteps {n : ℕ} (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) :
    List (RoundStep n) × List (RoundStep n) :=
  match copies with
  | [] => ([],[])
  | d :: ds =>
    let grid := MBQCQuantumGrid.affine d.1 d.2
    let h := cvqcPrivate10_placedBounds d ds hData hWork
    let e := mbqcSplitPlacement d.vertices data work h.1 h.2.1
    let tail := placedMBQCSteps (data+d.vertices) (work+d.vertices*7) ds h.2.2.1 h.2.2.2
    (grid.schedule.map (remapStep e) ++ tail.1,grid.downgradeSchedule.map (remapStep e) ++ tail.2)

theorem placedMBQCSteps_length {n : ℕ} (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) :
    (placedMBQCSteps data work copies hData hWork).1.length = (copies.map MBQCDimensions.edgeRounds).sum ∧
      (placedMBQCSteps data work copies hData hWork).2.length = (copies.map MBQCDimensions.terminalRounds).sum := by
  induction copies generalizing data work with
  | nil => simp [placedMBQCSteps]
  | cons d ds ih =>
    let h := cvqcPrivate10_placedBounds d ds hData hWork
    have hTail := ih (data+d.vertices) (work+d.vertices*7) h.2.2.1 h.2.2.2
    simp only [placedMBQCSteps,List.length_append,List.map_cons,List.sum_cons,hTail.1,hTail.2]
    dsimp only [MBQCDimensions.vertices,MBQCQuantumGrid.width]
    constructor
    · rw [List.length_map]
      exact congrArg (fun m => m + (ds.map MBQCDimensions.edgeRounds).sum)
        ((MBQCQuantumGrid.affine d.1 d.2).schedule_length)
    · rw [List.length_map]
      exact congrArg (fun m => m + (ds.map MBQCDimensions.terminalRounds).sum)
        ((MBQCQuantumGrid.affine d.1 d.2).downgradeSchedule_count)

private theorem cvqcPrivate10_remapStep_preserves_valid {n m : ℕ} (e : Fin n ↪ Fin m) (s : RoundStep n)
    (hi : s.inW.Nodup) (ho : s.outW.Nodup) :
    (remapStep e s).inW.Nodup ∧ (remapStep e s).outW.Nodup ∧ ∀ l ∈ (remapStep e s).circ, LayerOk l :=
  ⟨hi.map e.injective,ho.map e.injective,singletonLayers_layerOk _⟩

theorem placedMBQCSteps_valid {n : ℕ} (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) (step : RoundStep n)
    (hs : step ∈ (placedMBQCSteps data work copies hData hWork).1 ++ (placedMBQCSteps data work copies hData hWork).2) :
    step.inW.Nodup ∧ step.outW.Nodup ∧ ∀ l ∈ step.circ, LayerOk l := by
  induction copies generalizing data work with
  | nil => simp [placedMBQCSteps] at hs
  | cons d ds ih =>
    let grid := MBQCQuantumGrid.affine d.1 d.2
    let h := cvqcPrivate10_placedBounds d ds hData hWork
    let e := mbqcSplitPlacement d.vertices data work h.1 h.2.1
    let tail := placedMBQCSteps (data+d.vertices) (work+d.vertices*7) ds h.2.2.1 h.2.2.2
    change step ∈ (grid.schedule.map (remapStep e) ++ tail.1) ++ (grid.downgradeSchedule.map (remapStep e) ++ tail.2) at hs
    simp only [List.mem_append] at hs
    rcases hs with (he | ht) | hd | ht
    · obtain ⟨s,hm,rfl⟩ := List.mem_map.mp he
      have hg := grid.schedule_valid s hm
      exact cvqcPrivate10_remapStep_preserves_valid e s hg.1 hg.2.1
    · exact ih _ _ h.2.2.1 h.2.2.2 (List.mem_append_left _ ht)
    · obtain ⟨s,hm,rfl⟩ := List.mem_map.mp hd
      have hg := grid.downgradeSchedule_valid s hm
      exact cvqcPrivate10_remapStep_preserves_valid e s hg.1 hg.2.1
    · exact ih _ _ h.2.2.1 h.2.2.2 (List.mem_append_right _ ht)

/-- Place a whole serialized schedule on the same certified wire map,
including the original measurement ports and input-message order. -/
theorem remapMBQCRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (steps : List (RoundStep n)),
      f (tup [wireList (List.ofFn e),tup (steps.map roundCode)]) =
        tup ((steps.map (remapStep e)).map roundCode) := by
  obtain ⟨shift,hShift,hs⟩ := remapRoundCode_polytime
  obtain ⟨headers,hHeaders,hh⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨run,hRun,hr⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hShift)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let pack (w : Str) := selfDelim (field 0 w) ++ field 1 w
  have hPack : PolyTimeComputable pack := (StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1)
  refine ⟨run ∘ headers ∘ pack,hRun.comp (hHeaders.comp hPack),?_⟩
  intro n m e steps
  let a : Fin 2 → Str := ![wireList (List.ofFn e),tup (steps.map roundCode)]
  let w := tup (List.ofFn a)
  have h₀ : field 0 w = wireList (List.ofFn e) := hF 0 a
  have h₁ : field 1 w = tup (steps.map roundCode) := hF 1 a
  change run (headers (selfDelim (field 0 w) ++ field 1 w)) = _
  rw [h₀,h₁,hh,hr]
  have hStep (s : RoundStep n) : shift (tup [wireList (List.ofFn e),roundCode s]) = roundCode (remapStep e s) := hs e s
  simp only [List.flatMap_map,List.map_map,Function.comp_def,hStep]
  simp only [tup,List.flatMap_map]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCPlacedEncoding


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer UnaryTupleArithmetic

def mbqcBankJobCode (d : MBQCDimensions) (data work : ℕ) : Str := input (![d.1,d.2,data,work] : Fin 4 → ℕ)

def mbqcBankJobs (data work : ℕ) : List MBQCDimensions → List Str
  | [] => []
  | d :: ds => mbqcBankJobCode d data work :: mbqcBankJobs (data+d.vertices) (work+d.vertices*7) ds

theorem mbqcBankJobs_length (data work : ℕ) (ds : List MBQCDimensions) : (mbqcBankJobs data work ds).length = ds.length := by
  induction ds generalizing data work with
  | nil => rfl
  | cons d ds ih => simp [mbqcBankJobs,ih]

theorem mbqcBankJobs_at (data work : ℕ) (ds : List MBQCDimensions) (i : ℕ) (hi : i < ds.length) :
    (mbqcBankJobs data work ds)[i]'(by simpa only [mbqcBankJobs_length] using hi) =
      mbqcBankJobCode ds[i] (data + mbqcVertexCount (ds.take i)) (work + mbqcVertexCount (ds.take i)*7) := by
  induction ds generalizing data work i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [mbqcBankJobs,mbqcVertexCount]
    | succ i =>
      have hi' : i < ds.length := Nat.lt_of_succ_lt_succ hi
      simp only [mbqcBankJobs,List.take_succ_cons,List.getElem_cons_succ,mbqcVertexCount_cons,Nat.add_mul]
      rw [ih _ _ _ hi']
      simp only [Nat.add_assoc]

/-- Produce one native bank record per public copy. Each record uses the
exact area of the earlier copies to position that copy's data and work. -/
theorem mbqcBankJobs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (data work : ℕ) (ds : List MBQCDimensions),
      f (tup [unary data,unary work,tup (ds.map MBQCDimensions.code)]) = tup (mbqcBankJobs data work ds) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  obtain ⟨totals,hTotals,hTotal⟩ := mbqcCopyTotals_polytime
  obtain ⟨getVertex,hGetVertex,hV⟩ := tupField_polytime (0 : Fin 4)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose base hBase hB using (fun j : Fin 3 => tupField_polytime j)
  let item (j : Fin 3) := base j ∘ field 0
  have hItem (j : Fin 3) : PolyTimeComputable (item j) := (hBase j).comp (hField 0)
  let dimensions (w : Str) := lookup (tup [field 1 w,item 2 w])
  have hDimensions : PolyTimeComputable dimensions := hLookup.comp ((hField 1).tup2 (hItem 2))
  let earlier (w : Str) := take (tup [item 2 w,field 1 w])
  have hEarlier : PolyTimeComputable earlier := hTake.comp ((hItem 2).tup2 (hField 1))
  let area := getVertex ∘ totals ∘ earlier
  have hArea : PolyTimeComputable area := hGetVertex.comp (hTotals.comp hEarlier)
  let seven := StringTransducers.rewriteBits [] [] (fun _ => unary 7)
  have hSeven : PolyTimeComputable seven := StringTransducers.rewriteBits_polytime ..
  let dataAt (w : Str) := selfDelim (item 0 w ++ area w)
  let workAt (w : Str) := selfDelim (item 1 w ++ seven (area w))
  have hData : PolyTimeComputable dataAt := StringTransducers.selfDelim_polytime.comp ((hItem 0).append hArea)
  have hWork : PolyTimeComputable workAt := StringTransducers.selfDelim_polytime.comp ((hItem 1).append (hSeven.comp hArea))
  let job (w : Str) := selfDelim (dimensions w ++ dataAt w ++ workAt w)
  have hJob : PolyTimeComputable job := StringTransducers.selfDelim_polytime.comp ((hDimensions.append hData).append hWork)
  obtain ⟨emit,hEmit,he⟩ := NativeTemplateStream.indexedRows_polytime hJob
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  let full := count ∘ base 2
  have hFull : PolyTimeComputable full := hCount.comp (hBase 2)
  have hId : PolyTimeComputable (id : Str → Str) := by
    have hEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact hEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (tup [w,full w]),hEmit.comp (hId.tup2 hFull),?_⟩
  intro data work ds
  let codes := ds.map MBQCDimensions.code
  let head := tup [unary data,unary work,tup codes]
  have hCountEq (codes : List Str) : (codes.flatMap one) = unary codes.length := by
    induction codes with
    | nil => rfl
    | cons c cs ih => simp [one,StringTransducers.rewriteBits,ih,unary,List.replicate_succ]
  have hFullEq : full head = unary ds.length := by
    change count (base 2 head) = _
    rw [show base 2 head = tup codes from hB 2 ![unary data,unary work,tup codes],hc,hCountEq]
    simp [codes]
  have hSevenEq (n : ℕ) : seven (unary n) = unary (n*7) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change seven (List.replicate (n+1) true) = unary ((n+1)*7)
      rw [List.replicate_succ,Nat.succ_mul]
      change unary 7 ++ seven (unary n) = _
      rw [ih]
      exact (List.replicate_add 7 (n*7) true).symm.trans (congrArg unary (Nat.add_comm _ _))
  have hJobEq (i : ℕ) (hi : i < ds.length) :
      job (tup [head,unary i]) = selfDelim ((mbqcBankJobs data work ds).getD i []) := by
    let w := tup [head,unary i]
    have hHead : field 0 w = head := hF 0 ![head,unary i]
    have hIdx : field 1 w = unary i := hF 1 ![head,unary i]
    have hItems (j : Fin 3) : item j w = (![unary data,unary work,tup codes] : Fin 3 → Str) j := by
      change base j (field 0 w) = _
      rw [hHead]
      exact hB j ![unary data,unary work,tup codes]
    have hi' : i < codes.length := by simpa only [codes,List.length_map] using hi
    have hDim : dimensions w = ds[i].code := by
      change lookup (tup [field 1 w,item 2 w]) = _
      rw [hIdx,show item 2 w = tup codes from hItems 2,hl _ _ hi']
      change (ds.map MBQCDimensions.code)[i] = _
      rw [List.getElem_map]
    have hEarlierEq : earlier w = tup ((ds.take i).map MBQCDimensions.code) := by
      change take (tup [item 2 w,field 1 w]) = _
      rw [hIdx,show item 2 w = tup codes from hItems 2,ht _ _ hi'.le]
      simp only [codes,List.map_take]
    have hTotalEq : area w = unary (mbqcVertexCount (ds.take i)) := by
      change getVertex (totals (earlier w)) = _
      rw [hEarlierEq,hTotal]
      exact hV ![unary (mbqcVertexCount (ds.take i)),unary (((ds.take i).map MBQCDimensions.edgeRounds).sum),
        unary (((ds.take i).map MBQCDimensions.terminalRounds).sum),unary (((ds.take i).map MBQCDimensions.coreWidth).sum)]
    have hj : i < (mbqcBankJobs data work ds).length := by simpa only [mbqcBankJobs_length] using hi
    change selfDelim (dimensions w ++ selfDelim (item 0 w ++ area w) ++ selfDelim (item 1 w ++ seven (area w))) = _
    rw [hDim,hTotalEq,show item 0 w = unary data from hItems 0,show item 1 w = unary work from hItems 1,
      hSevenEq,List.getD_eq_getElem _ _ hj,mbqcBankJobs_at _ _ _ _ hi]
    rw [show unary data ++ unary (mbqcVertexCount (ds.take i)) = unary (data+mbqcVertexCount (ds.take i)) from
      (List.replicate_add _ _ true).symm,show unary work ++ unary (mbqcVertexCount (ds.take i)*7) =
        unary (work+mbqcVertexCount (ds.take i)*7) from (List.replicate_add _ _ true).symm]
    simp [mbqcBankJobCode,MBQCDimensions.code,input,tup,List.append_assoc]
  change emit (tup [head,full head]) = _
  rw [hFullEq,he]
  rw [List.flatMap_congr (fun i hi => hJobEq i (List.mem_range.mp hi))]
  have hList : (List.range ds.length).map (fun i => (mbqcBankJobs data work ds).getD i []) = mbqcBankJobs data work ds := by
    apply List.ext_getElem
    · simp [mbqcBankJobs_length]
    · intro i _ hi
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hi]
  calc
    _ = tup ((List.range ds.length).map (fun i => (mbqcBankJobs data work ds).getD i [])) := by
      simp only [tup,List.flatMap_map]
    _ = _ := congrArg tup hList

private theorem cvqcPrivate11_mbqcOneBank_polytime : ∃ sweep finish : Str → Str, PolyTimeComputable sweep ∧ PolyTimeComputable finish ∧
    ∀ (d : MBQCDimensions) (data work n : ℕ) (hData : data+d.vertices ≤ work) (hWork : work+d.vertices*7 ≤ n),
      let grid := MBQCQuantumGrid.affine d.1 d.2
      let e := mbqcSplitPlacement d.vertices data work hData hWork
      sweep (mbqcBankJobCode d data work) = tup ((grid.schedule.map (remapStep e)).map roundCode) ∧
        finish (mbqcBankJobCode d data work) = tup ((grid.downgradeSchedule.map (remapStep e)).map roundCode) := by
  obtain ⟨compact,hCompact,hc⟩ := affineMBQCSchedule_polytime
  obtain ⟨terminal,hTerminal,ht⟩ := affineMBQCDowngradeSchedule_polytime
  obtain ⟨wire,hWire,hw⟩ := mbqcSplitPlacement_word_polytime
  obtain ⟨remap,hRemap,hr⟩ := remapMBQCRounds_polytime
  obtain ⟨area,hArea,ha⟩ := mul (argument (1 : Fin 4)) (argument 0)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let dimensions (w : Str) := tup [field 0 w,field 1 w]
  have hDimensions : PolyTimeComputable dimensions := (hField 0).tup2 (hField 1)
  let locations (w : Str) := tup [area w,field 2 w,field 3 w]
  have hLocations : PolyTimeComputable locations := by
    apply tuple_polytime [area,field 2,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hArea
    · exact hField 2
    · exact hField 3
  let positioned := wire ∘ locations
  have hPositioned : PolyTimeComputable positioned := hWire.comp hLocations
  refine ⟨fun w => remap (tup [positioned w,compact (dimensions w)]),fun w => remap (tup [positioned w,terminal (dimensions w)]),
    hRemap.comp (hPositioned.tup2 (hCompact.comp hDimensions)),hRemap.comp (hPositioned.tup2 (hTerminal.comp hDimensions)),?_⟩
  intro d data work n hData hWork
  let e : Fin (MBQCQuantumGrid.width d.1 d.2) ↪ Fin n := mbqcSplitPlacement d.vertices data work hData hWork
  let w := mbqcBankJobCode d data work
  let a : Fin 4 → ℕ := ![d.1,d.2,data,work]
  have he (i : Fin 4) : field i w = unary (a i) := hF i (fun j => unary (a j))
  have hDim : dimensions w = tup [unary d.1,unary d.2] := by
    dsimp only [dimensions]
    rw [he 0,he 1]
    rfl
  have hPos : positioned w = wireList (List.ofFn e) := by
    change wire (tup [area w,field 2 w,field 3 w]) = _
    rw [show area w = unary d.vertices from ha a,he 2,he 3]
    exact hw d.vertices data work n hData hWork
  constructor
  · change remap (tup [positioned w,compact (dimensions w)]) = _
    rw [hPos,hDim,hc]
    exact hr e (MBQCQuantumGrid.affine d.1 d.2).schedule
  · change remap (tup [positioned w,terminal (dimensions w)]) = _
    rw [hPos,hDim]
    have hOut := ht d.1 d.2
    change terminal (tup [unary d.1,unary d.2]) = _ at hOut
    rw [hOut]
    exact hr e (MBQCQuantumGrid.affine d.1 d.2).downgradeSchedule

private theorem cvqcPrivate11_tup_append (ls rs : List Str) : tup (ls ++ rs) = tup ls ++ tup rs := List.flatMap_append ..

/-- Compile both passes across consecutive physical copy banks. Input
framing is the ordered list of public copy-bank records. -/
theorem placedMBQCSteps_fromJobs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n data work : ℕ) (copies : List MBQCDimensions)
      (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n),
      f (tup (mbqcBankJobs data work copies)) =
        let p := placedMBQCSteps data work copies hData hWork
        tup [tup (p.1.map roundCode),tup (p.2.map roundCode)] := by
  obtain ⟨edges,finish,hEdges,hFinish,h⟩ := cvqcPrivate11_mbqcOneBank_polytime
  obtain ⟨sweep,hSweep,hs⟩ := StackMachineComposition.TupleMap.map_polytime hEdges
  obtain ⟨terminal,hTerminal,ht⟩ := StackMachineComposition.TupleMap.map_polytime hFinish
  refine ⟨fun w => tup [sweep w,terminal w],hSweep.tup2 hTerminal,?_⟩
  intro n data work copies hData hWork
  have hAll (data work : ℕ) (copies : List MBQCDimensions)
      (hi : data+mbqcVertexCount copies ≤ work) (hj : work+mbqcVertexCount copies*7 ≤ n) :
      let p := placedMBQCSteps data work copies hi hj
      ((mbqcBankJobs data work copies).flatMap edges) = tup (p.1.map roundCode) ∧
      ((mbqcBankJobs data work copies).flatMap finish) = tup (p.2.map roundCode) := by
    induction copies generalizing data work with
    | nil => exact ⟨rfl,rfl⟩
    | cons d ds ih =>
      have hi₁ : data+d.vertices ≤ work := by rw [mbqcVertexCount_cons] at hi; omega
      have hj₁ : work+d.vertices*7 ≤ n := by rw [mbqcVertexCount_cons,Nat.add_mul] at hj; omega
      have hi₂ : data+d.vertices+mbqcVertexCount ds ≤ work+d.vertices*7 := by rw [mbqcVertexCount_cons] at hi; omega
      have hj₂ : work+d.vertices*7+mbqcVertexCount ds*7 ≤ n := by rw [mbqcVertexCount_cons,Nat.add_mul] at hj; omega
      have hHead := h d data work n hi₁ hj₁
      have hTail := ih (data+d.vertices) (work+d.vertices*7) hi₂ hj₂
      simp only [mbqcBankJobs,List.flatMap_cons,placedMBQCSteps,List.map_append,cvqcPrivate11_tup_append,hHead.1,hHead.2,hTail.1,hTail.2]
      constructor <;> first | rfl | trivial
  change tup [sweep (tup (mbqcBankJobs data work copies)),terminal (tup (mbqcBankJobs data work copies))] = _
  rw [hs,ht,(hAll data work copies hData hWork).1,(hAll data work copies hData hWork).2]

/-- Uniform honest MBQC sweep and downgrade passes from public geometry
and the two physical bank offsets. -/
theorem placedMBQCSteps_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n data work : ℕ) (ds : List MBQCDimensions)
      (hData : data+mbqcVertexCount ds ≤ work) (hWork : work+mbqcVertexCount ds*7 ≤ n),
      f (tup [unary data,unary work,tup (ds.map MBQCDimensions.code)]) =
        let p := placedMBQCSteps data work ds hData hWork
        tup [tup (p.1.map roundCode),tup (p.2.map roundCode)] := by
  obtain ⟨jobs,hJobs,hj⟩ := mbqcBankJobs_polytime
  obtain ⟨encode,hEncode,he⟩ := placedMBQCSteps_fromJobs_polytime
  refine ⟨encode ∘ jobs,hEncode.comp hJobs,?_⟩
  intro n data work ds hData hWork
  simp only [Function.comp_apply,hj,he n data work ds hData hWork]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCSourceFaultSupport


set_option autoImplicit false

namespace QSampVerif

open scoped Classical

private def cvqcPrivate12_sourceCopySizes (plans : List MBQCCopyPlan) : List ℕ :=
  (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices

/-- Locate a retained source vertex in the same consecutive copy blocks
used by the compiled verifier. An unused slot returns the roster length. -/
def mbqcSourceCopyOwner (plans : List MBQCCopyPlan) (slot : ℕ) : ℕ :=
  (mbqcCopyAtRound (cvqcPrivate12_sourceCopySizes plans) slot).1

private theorem cvqcPrivate12_copyAtRound_index {sizes : List ℕ} (i : ℕ) (hi : i < sizes.length) (s : ℕ) (h : s < sizes[i]) :
    mbqcCopyAtRound sizes ((sizes.take i).sum+s) = (i,s) := by
  induction sizes generalizing i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero =>
      change s < n at h
      simp only [List.take_zero,List.sum_nil,zero_add]
      rw [mbqcCopyAtRound,if_pos h]
    | succ i =>
      have hi' : i < ns.length := by simpa using hi
      have hiS : s < ns[i] := by simpa using h
      change mbqcCopyAtRound (n::ns) (n+(ns.take i).sum+s) = (i+1,s)
      have hN : ¬ n+(ns.take i).sum+s < n := by omega
      rw [mbqcCopyAtRound,if_neg hN,show n+(ns.take i).sum+s-n = (ns.take i).sum+s by omega,ih i hi' hiS]

/-- Every vertex used by a compiled copy maps back to that exact copy.
This is the same offset and column-major ordering used for initial pads
and for the chronological retained preparation bank. -/
theorem mbqcSourceCopyOwner_copy (plans : List MBQCCopyPlan) (i : Fin plans.length) (row col : ℕ)
    (hr : row < plans[i].shape.rows) (hc : col < plans[i].shape.columns) :
    mbqcSourceCopyOwner plans (mbqcPlanVertices (plans.take i.val)+col*plans[i].shape.rows+row) = i.val := by
  let sizes := cvqcPrivate12_sourceCopySizes plans
  have hi : i.val < sizes.length := by simp [sizes,cvqcPrivate12_sourceCopySizes,i.isLt]
  have hSize : sizes[i.val] = plans[i].shape.columns * plans[i].shape.rows := by
    simp only [sizes,cvqcPrivate12_sourceCopySizes,List.getElem_map,MBQCDimensions.vertices,MBQCCopyPlan.dimensions]
    rfl
  have hLocal : col*plans[i].shape.rows+row < sizes[i.val] := by
    rw [hSize]
    calc
      _ < (col+1)*plans[i].shape.rows := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ plans[i].shape.columns*plans[i].shape.rows := Nat.mul_le_mul_right _ (by omega)
  have hOffset : mbqcPlanVertices (plans.take i.val) = (sizes.take i.val).sum := by
    simp only [mbqcPlanVertices,sizes,cvqcPrivate12_sourceCopySizes,List.map_take]
  unfold mbqcSourceCopyOwner
  rw [hOffset,add_assoc,cvqcPrivate12_copyAtRound_index i.val hi _ hLocal]

/-- Source defects affect just the copies containing one of their used
vertices. Padding vertices after the copy roster add no faulty copy. -/
def mbqcTouchedCopies {K : ℕ} (plans : List MBQCCopyPlan) (defects : Finset (Fin K)) : Finset (Fin plans.length) :=
  Finset.univ.filter fun i => ∃ v ∈ defects, mbqcSourceCopyOwner plans v.val = i.val

theorem mbqcTouchedCopies_card_le {K : ℕ} (plans : List MBQCCopyPlan) (defects : Finset (Fin K)) :
    (mbqcTouchedCopies plans defects).card ≤ defects.card := by
  have hImage : (mbqcTouchedCopies plans defects).image Fin.val ⊆
      defects.image (fun v => mbqcSourceCopyOwner plans v.val) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,hv,hvJ⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨v,hv,hvJ⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card hImage).trans Finset.card_image_le

/-- An unaffected copy's actual local vertex coordinates never select a
marked source defect. -/
theorem mbqcTouchedCopies_unaffected {K : ℕ} (plans : List MBQCCopyPlan) (defects : Finset (Fin K))
    (i : Fin plans.length) (hSafe : i ∉ mbqcTouchedCopies plans defects) (row col : ℕ)
    (hr : row < plans[i].shape.rows) (hc : col < plans[i].shape.columns) (v : Fin K)
    (hV : v.val = mbqcPlanVertices (plans.take i.val)+col*plans[i].shape.rows+row) : v ∉ defects := by
  intro hv
  apply hSafe
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,hv,by rw [hV,mbqcSourceCopyOwner_copy plans i row col hr hc]⟩⟩

/-- The actual vertices of a raw copy inject into its ordered retained
source slots. Unused tail slots lie outside this layout. -/
def mbqcCopySourceSlot {K : ℕ} (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K)
    (i : Fin plans.length) (row : Fin plans[i].shape.rows) (col : Fin plans[i].shape.columns) : Fin K :=
  ⟨MBQCCopyLayout.vertexIndex plans[i].shape.rows row.val col.val (mbqcPlanVertices (plans.take i.val)), by
    apply (MBQCCopyLayout.vertexIndex_lt row.isLt col.isLt).trans_le
    apply le_trans _ hFit
    let sizes := cvqcPrivate12_sourceCopySizes plans
    have hi : i.val < sizes.length := by simp [sizes,cvqcPrivate12_sourceCopySizes,i.isLt]
    have hTake : mbqcPlanVertices (plans.take i.val) = (sizes.take i.val).sum := by
      simp only [mbqcPlanVertices,sizes,cvqcPrivate12_sourceCopySizes,List.map_take]
    have hSize : sizes[i.val] = plans[i].shape.columns*plans[i].shape.rows := by
      simp only [sizes,cvqcPrivate12_sourceCopySizes,List.getElem_map,MBQCDimensions.vertices,MBQCCopyPlan.dimensions]
      rfl
    change _ ≤ sizes.sum
    rw [hTake,← hSize,← List.sum_singleton (x := sizes[i.val]),← List.sum_append,← List.take_succ_eq_append_getElem hi]
    have hWhole : sizes.sum = (sizes.take (i.val+1)).sum + (sizes.drop (i.val+1)).sum := by
      rw [← List.sum_append,List.take_append_drop]
    omega⟩

/-- The complete local input of an unaffected copy agrees with its
original input, by the compiled source slot order. -/
theorem mbqcCopySourceSlot_agrees {K : ℕ} {T : Type*} (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K)
    (defects : Finset (Fin K)) (ideal actual : Fin K → T) (hAgree : ∀ v ∉ defects, actual v = ideal v)
    (i : Fin plans.length) (hSafe : i ∉ mbqcTouchedCopies plans defects) :
    (fun row col => actual (mbqcCopySourceSlot plans hFit i row col)) =
      fun row col => ideal (mbqcCopySourceSlot plans hFit i row col) := by
  funext row col
  apply hAgree
  exact mbqcTouchedCopies_unaffected plans defects i hSafe row.val col.val row.isLt col.isLt _ rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalInitialPadCoins


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity MBQCPadWord

private def cvqcPrivate13_seedSplit : Qubits 4 ≃ Bool × Qubits 3 :=
  (Fin.consEquiv (fun _ : Fin 4 => Bool)).symm

private theorem cvqcPrivate13_initialPadBit (b : Bool) : mbqcReportDecodeEquiv 0 b = (b.toNat : ZMod 2) := by
  cases b <;> decide

/-- An ideal computational label and the original four fresh seed
bits give the exact uniform key pair plus its unused seed bit. -/
def originalComputationalPadCoins : Bool × Qubits 4 ≃ Key × Bool :=
  let toPhase := (bitsEquivFin 3).trans (ZMod.finEquiv 8)
  let split := ((Equiv.refl Bool).prodCongr cvqcPrivate13_seedSplit).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  (split.trans (Equiv.prodAssoc _ _ _).symm).trans (((mbqcReportDecodeEquiv 0).prodCongr toPhase).prodCongr (Equiv.refl _))

theorem originalComputationalPadCoins_key (label : Bool) (seed : Qubits 4) :
    (originalComputationalPadCoins (label,seed)).1 = rspInitialPadKeyOfCoins (.computational label) seed := by
  change (mbqcReportDecodeEquiv 0 label,ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail seed))) = _
  rw [cvqcPrivate13_initialPadBit]
  rfl

/-- An ideal equatorial label, including the original four-valued
basis choice, and the same seed give the exact uniform key pair plus
the three unused seed bits. -/
noncomputable def originalEquatorialPadCoins : (Fin 4 × Bool) × Qubits 4 ≃ Key × Qubits 3 :=
  let split := ((Equiv.refl (Fin 4 × Bool)).prodCongr cvqcPrivate13_seedSplit).trans (Equiv.prodAssoc _ _ _).symm
  split.trans ((((Equiv.refl _).prodCongr (mbqcReportDecodeEquiv 0)).trans rspEquatorPadEquiv).prodCongr (Equiv.refl _))

theorem originalEquatorialPadCoins_key (choice : Fin 4) (label : Bool) (seed : Qubits 4) :
    (originalEquatorialPadCoins ((choice,label),seed)).1 =
      rspInitialPadKeyOfCoins (.equatorial (rspEquatorPhase choice label)) seed := by
  change rspEquatorPadEquiv ((choice,label),mbqcReportDecodeEquiv 0 (seed 0)) = _
  rw [cvqcPrivate13_initialPadBit,rspEquatorPad_apply]
  rfl

end QSampVerif.HNTest

end


