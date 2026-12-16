-- Prove2me | Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
-- name    : CVQC_QuantumCircuits_83948099e6
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:06:28.821034+00:00
-- url     : https://prove2.me/theorems/fbb092f6-eaed-5c53-a330-a71bff608817
-- title:
--   Ticket rows, packed reports, and dynamic wire placement
-- statement:
--   - **Ticket Rows.** Each row carries the original width and its index, both in unary.
--   - **Unary Tuple Arithmetic.** Common input convention for the wire arithmetic of a circuit generator.
--   - **Packet Transfer.** Transfer the reconstructed packet into the original prover first-round input wires. The source register is disjoint, so it can be retained without affecting quantum data.
--   - **Unary Fixed Division.** Divide a unary number by a positive fixed constant. The quotient is emitted in unary, one symbol per complete group.
--
--   The corresponding formal source files are [Lem_QSampVerif_TicketRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketRows.lean), [Lem_QSampVerif_UnaryTupleArithmetic](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UnaryTupleArithmetic.lean), [Lem_QSampVerif_NativePacketTransfer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketTransfer.lean), [Lem_QSampVerif_UnaryFixedDivision](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UnaryFixedDivision.lean), [Lem_QSampVerif_NativePacketResponse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketResponse.lean), [Lem_QSampVerif_NativeGroupedOr](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeGroupedOr.lean), [Lem_QSampVerif_COCircuitInputLoading](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_COCircuitInputLoading.lean), [Lem_QSampVerif_UnaryVariableDivision](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UnaryVariableDivision.lean), [Lem_QSampVerif_DynamicWirePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DynamicWirePlacement.lean), [Lem_QSampVerif_TicketReflectionSerializer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketReflectionSerializer.lean), [Lem_QSampVerif_UnaryCeilingPower](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UnaryCeilingPower.lean), [Lem_QSampVerif_PhysicalGateTags](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PhysicalGateTags.lean), [Lem_QSampVerif_NativeJointReadoutFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeJointReadoutFlag.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketRows.lean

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

import Definitions.hex_f4.hex_80.Def_CVQC_QuantumCircuits_406c54402f
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_0a.hex_6d.Def_QSampVerif_CorrectWithin
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TicketRows


set_option autoImplicit false

namespace QSampVerif.TicketRows

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

/-- Each row carries the original width and its index, both in unary. -/
def rowInput (width index : ℕ) : Str := tup [unary width, unary index]

/-- Store the row records in index order, from zero through `width - 1`. -/
def rowInputs (width : ℕ) : List Str := (List.range width).map (rowInput width)

private inductive cvqcPrivate1_Stack where
  | input | width | pending | index | scratch | reversed | output
  deriving DecidableEq

private instance cvqcPrivate1_instFintypeStack : Fintype cvqcPrivate1_Stack where
  elems := {.input, .width, .pending, .index, .scratch, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate1_Label where
  | startRows | next | field (index : Bool) | restore (index : Bool) | advance
  | discardWidth | discardIndex | finish
  deriving DecidableEq, Fintype

private def cvqcPrivate1_register (index : Bool) : cvqcPrivate1_Stack := if index then .index else .width

private def cvqcPrivate1_initWrites : List (cvqcPrivate1_Stack × Bool) := [(.width, true), (.pending, true)]

private def cvqcPrivate1_fieldWrites : List (cvqcPrivate1_Stack × Bool) := (.scratch, true) :: List.replicate 4 (.reversed, true)

private def cvqcPrivate1_terminator (index : Bool) : Str := if index then [true, false, false] else [true, false]

private def cvqcPrivate1_afterField (index : Bool) : cvqcPrivate1_Label := if index then .advance else .field true

private def cvqcPrivate1_program : cvqcPrivate1_Label → Stmt cvqcPrivate1_Stack cvqcPrivate1_Label
  | .startRows => sweep .input (fun _ => cvqcPrivate1_initWrites) .startRows (jump .next)
  | .next => onPop .pending (fun _ => jump (.field false)) (jump .discardWidth)
  | .field index => sweep (cvqcPrivate1_register index) (fun _ => cvqcPrivate1_fieldWrites) (.field index)
      (write ((cvqcPrivate1_terminator index).map (fun b => (.reversed, b))) (jump (.restore index)))
  | .restore index => sweep .scratch (fun b => [(cvqcPrivate1_register index, b)]) (.restore index) (jump (cvqcPrivate1_afterField index))
  | .advance => write [(.index, true)] (jump .next)
  | .discardWidth => sweep .width (fun _ => []) .discardWidth (jump .discardIndex)
  | .discardIndex => sweep .index (fun _ => []) .discardIndex (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate1_Config := Cfg cvqcPrivate1_Stack cvqcPrivate1_Label
private abbrev cvqcPrivate1_Run (a b : cvqcPrivate1_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate1_program) a (some b) t

private structure cvqcPrivate1_Registers where
  inp : Str := []
  width : ℕ := 0
  pending : ℕ := 0
  index : ℕ := 0
  scratch : ℕ := 0
  rev : Str := []
  out : Str := []

private def cvqcPrivate1_Registers.cvqcPrivate1_store (r : cvqcPrivate1_Registers) : Stacks cvqcPrivate1_Stack
  | .input => r.inp
  | .width => unary r.width
  | .pending => unary r.pending
  | .index => unary r.index
  | .scratch => unary r.scratch
  | .reversed => r.rev
  | .output => r.out

private def cvqcPrivate1_live (l : cvqcPrivate1_Label) (w j p : ℕ) (rev : Str) : cvqcPrivate1_Config :=
  cfg l ({ width := w, pending := p, index := j, rev := rev } : cvqcPrivate1_Registers).cvqcPrivate1_store

private def cvqcPrivate1_initial (inp : Str) : cvqcPrivate1_Config := cfg .startRows ({ inp := inp } : cvqcPrivate1_Registers).cvqcPrivate1_store

private def cvqcPrivate1_final (out : Str) : cvqcPrivate1_Config := ⟨none, none, ({ out := out } : cvqcPrivate1_Registers).cvqcPrivate1_store⟩

private theorem cvqcPrivate1_flattenUnary (k n : ℕ) : (List.replicate n (unary k)).flatten = unary (k * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm]
    exact (List.replicate_add k (k * n) true).symm

private theorem cvqcPrivate1_frame_unary (n : ℕ) : (unary n).flatMap (fun b => [true, b]) = unary (2 * n) := by
  simpa [unary, List.flatMap_replicate, Nat.mul_comm] using cvqcPrivate1_flattenUnary 2 n

private def cvqcPrivate1_fieldBytes (index : Bool) (n : ℕ) : Str := unary (4 * n) ++ cvqcPrivate1_terminator index

private theorem cvqcPrivate1_rowBytes (w j : ℕ) : selfDelim (rowInput w j) = cvqcPrivate1_fieldBytes false w ++ cvqcPrivate1_fieldBytes true j := by
  simp only [rowInput, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, selfDelim, cvqcPrivate1_frame_unary,
    List.flatMap_append, cvqcPrivate1_fieldBytes, cvqcPrivate1_terminator, ↓reduceIte, Bool.false_eq_true, List.append_assoc]
  rw [show 2 * (2 * w) = 4 * w by omega, show 2 * (2 * j) = 4 * j by omega]
  rfl

private def cvqcPrivate1_initializeRun (w : ℕ) : cvqcPrivate1_Run (cvqcPrivate1_initial (unary w)) (cvqcPrivate1_live .next w 0 w []) (w + 1) := by
  let R : cvqcPrivate1_Registers := {inp := unary w}
  have h := sweepExecution cvqcPrivate1_program cvqcPrivate1_Stack.input (fun _ => cvqcPrivate1_initWrites) .startRows (jump .next)
    rfl (by decide) R.cvqcPrivate1_store
  have hIn : R.cvqcPrivate1_store .input = unary w := rfl
  rw [hIn, stepAux_jump] at h
  have hWords : (unary w).flatMap (fun _ => cvqcPrivate1_initWrites) = (List.replicate w cvqcPrivate1_initWrites).flatten := by
    simp [unary, List.flatMap_replicate]
  rw [hWords] at h
  have hStore : deposit (List.replicate w cvqcPrivate1_initWrites).flatten (Function.update R.cvqcPrivate1_store .input []) =
      ({ width := w, pending := w } : cvqcPrivate1_Registers).cvqcPrivate1_store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [R, cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_initWrites, unary]
  rw [hStore] at h
  simpa [R, cvqcPrivate1_initial, cvqcPrivate1_live, unary] using h

private def cvqcPrivate1_param (R : cvqcPrivate1_Registers) (index : Bool) : ℕ := if index then R.index else R.width

private def cvqcPrivate1_setParam (R : cvqcPrivate1_Registers) (index : Bool) (n : ℕ) : cvqcPrivate1_Registers :=
  if index then {R with index := n} else {R with width := n}

private def cvqcPrivate1_fieldRun (index : Bool) (R : cvqcPrivate1_Registers) (hScratch : R.scratch = 0) :
    let n := cvqcPrivate1_param R index
    cvqcPrivate1_Run (cfg (.field index) R.cvqcPrivate1_store)
      (cfg (cvqcPrivate1_afterField index) {R with rev := (cvqcPrivate1_fieldBytes index n).reverse ++ R.rev}.cvqcPrivate1_store) (2 * (n + 1)) := by
  let n := cvqcPrivate1_param R index
  let R₁ := {cvqcPrivate1_setParam R index 0 with scratch := n, rev := unary (4 * n) ++ R.rev}
  let out := (cvqcPrivate1_fieldBytes index n).reverse ++ R.rev
  let R₂ := {R₁ with rev := out}
  let destination := cvqcPrivate1_register index
  let finish : Stmt cvqcPrivate1_Stack cvqcPrivate1_Label :=
    write ((cvqcPrivate1_terminator index).map (fun b => (cvqcPrivate1_Stack.reversed, b))) (jump (.restore index))
  have h := sweepExecution cvqcPrivate1_program destination (fun _ => cvqcPrivate1_fieldWrites) (.field index) finish
    rfl (by cases index <;> decide) R.cvqcPrivate1_store
  have hParam : R.cvqcPrivate1_store destination = unary n := by cases index <;> rfl
  rw [hParam] at h
  have hWords : (unary n).flatMap (fun _ => cvqcPrivate1_fieldWrites) = (List.replicate n cvqcPrivate1_fieldWrites).flatten := by
    simp [unary, List.flatMap_replicate]
  rw [hWords] at h
  have hStore : deposit (List.replicate n cvqcPrivate1_fieldWrites).flatten
      (Function.update R.cvqcPrivate1_store destination []) = R₁.cvqcPrivate1_store := by
    funext k
    rw [deposit_replicate_apply]
    cases index <;> cases k <;> simp [R₁, n, cvqcPrivate1_param, cvqcPrivate1_setParam, destination, cvqcPrivate1_register, cvqcPrivate1_Registers.cvqcPrivate1_store,
      cvqcPrivate1_fieldWrites, unary, hScratch]
    all_goals exact cvqcPrivate1_flattenUnary 4 _
  rw [hStore] at h
  dsimp only [finish] at h
  rw [stepAux_write, stepAux_jump] at h
  have hTerm : deposit ((cvqcPrivate1_terminator index).map (fun b => (cvqcPrivate1_Stack.reversed, b))) R₁.cvqcPrivate1_store = R₂.cvqcPrivate1_store := by
    have hOut : out = (cvqcPrivate1_terminator index).reverse ++ (unary (4 * n) ++ R.rev) := by
      simp [out, cvqcPrivate1_fieldBytes, List.reverse_append, List.append_assoc, unary]
    funext k
    rw [deposit_apply]
    cases index <;> cases k <;> simp [R₁, R₂, cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_terminator, hOut]
  rw [hTerm] at h
  have hR := transferExecution cvqcPrivate1_program cvqcPrivate1_Stack.scratch destination (.restore index)
    (jump (cvqcPrivate1_afterField index)) rfl (by cases index <;> decide) R₂.cvqcPrivate1_store
  rw [stepAux_jump] at hR
  have hRestore : Function.update (Function.update R₂.cvqcPrivate1_store .scratch []) destination
      ((R₂.cvqcPrivate1_store .scratch).reverse ++ R₂.cvqcPrivate1_store destination) = {R with rev := out}.cvqcPrivate1_store := by
    funext k
    cases index <;> cases k <;> simp [R₁, R₂, n, cvqcPrivate1_param, cvqcPrivate1_setParam, destination, cvqcPrivate1_register, cvqcPrivate1_Registers.cvqcPrivate1_store,
      unary, hScratch]
  rw [hRestore] at hR
  simpa [R₁, R₂, out, cvqcPrivate1_Registers.cvqcPrivate1_store, unary, two_mul] using thenRun h hR

private def cvqcPrivate1_rowRun (w j p : ℕ) (rev : Str) :
    cvqcPrivate1_Run (cvqcPrivate1_live .next w j (p + 1) rev) (cvqcPrivate1_live .next w (j + 1) p ((selfDelim (rowInput w j)).reverse ++ rev))
      (2 * (w + 1) + 2 * (j + 1) + 2) := by
  let R : cvqcPrivate1_Registers := {width := w, pending := p, index := j, rev := rev}
  let S : cvqcPrivate1_Registers := {R with rev := (cvqcPrivate1_fieldBytes false w).reverse ++ rev}
  let T : cvqcPrivate1_Registers := {S with rev := (cvqcPrivate1_fieldBytes true j).reverse ++ S.rev}
  have hBegin : cvqcPrivate1_Run (cvqcPrivate1_live .next w j (p + 1) rev) (cfg (.field false) R.cvqcPrivate1_store) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate1_program .next) none _) = _
    rw [cvqcPrivate1_program, stepAux_onPop]
    change some (stepAux (jump (cvqcPrivate1_Label.field false)) (some true)
      (Function.update ({R with pending := p + 1}.cvqcPrivate1_store) .pending (unary p))) = _
    rw [stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  have hA := cvqcPrivate1_fieldRun false R rfl
  have hB := cvqcPrivate1_fieldRun true S rfl
  have hAdvance : cvqcPrivate1_Run (cfg .advance T.cvqcPrivate1_store) (cvqcPrivate1_live .next w (j + 1) p T.rev) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate1_program .advance) none _) = _
    rw [cvqcPrivate1_program, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  have h := thenRun (thenRun (thenRun hBegin hA) hB) hAdvance
  rw [cvqcPrivate1_rowBytes, List.reverse_append, List.append_assoc]
  have hTime : 1 + (2 * (w + 1)) + (2 * (j + 1)) + 1 = 2 * (w + 1) + 2 * (j + 1) + 2 := by omega
  rw [← hTime]
  exact h

private def cvqcPrivate1_rowsRun (w j p : ℕ) (rev : Str) (hBound : j + p ≤ w) :
    let bytes := tup ((List.range' j p).map (rowInput w))
    cvqcPrivate1_Run (cvqcPrivate1_live .next w j p rev) (cvqcPrivate1_live .next w (j + p) 0 (bytes.reverse ++ rev)) (10 * (w + 1) * p) := by
  induction p generalizing j rev with
  | zero =>
    simp only [List.range'_zero, List.map_nil, tup, List.flatMap_nil, List.reverse_nil, List.nil_append,
      Nat.add_zero, Nat.mul_zero]
    exact EvalsToInTime.refl _ _
  | succ p ih =>
    have hRow := cvqcPrivate1_rowRun w j p rev
    have hTail := ih (j + 1) ((selfDelim (rowInput w j)).reverse ++ rev) (by omega)
    have h := thenRun hRow hTail
    have hCount : j + 1 + p = j + (p + 1) := by omega
    have hTime : 2 * (w + 1) + 2 * (j + 1) + 2 + 10 * (w + 1) * p ≤ 10 * (w + 1) * (p + 1) := by
      rw [Nat.mul_add (10 * (w + 1)) p 1, Nat.mul_one]
      omega
    simpa only [List.range'_succ, List.map_cons, tup, List.flatMap_cons, List.reverse_append,
      List.append_assoc, hCount] using weaken h hTime

private def cvqcPrivate1_finishRun (w j : ℕ) (out : Str) :
    cvqcPrivate1_Run (cvqcPrivate1_live .next w j 0 out.reverse) (cvqcPrivate1_final out) (1 + (w + 1) + (j + 1) + (out.length + 1)) := by
  let R : cvqcPrivate1_Registers := {width := w, index := j, rev := out.reverse}
  let S : cvqcPrivate1_Registers := {R with width := 0}
  let T : cvqcPrivate1_Registers := {S with index := 0}
  have hFirst : cvqcPrivate1_Run (cvqcPrivate1_live .next w j 0 out.reverse) (cfg .discardWidth R.cvqcPrivate1_store) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate1_program .next) none _) = _
    rw [cvqcPrivate1_program, stepAux_onPop]
    rfl
  have hWidth := discardExecution cvqcPrivate1_program cvqcPrivate1_Stack.width .discardWidth (jump .discardIndex) rfl R.cvqcPrivate1_store
  have hIndex := discardExecution cvqcPrivate1_program cvqcPrivate1_Stack.index .discardIndex (jump .finish) rfl S.cvqcPrivate1_store
  have hOutput := transferExecution cvqcPrivate1_program cvqcPrivate1_Stack.reversed .output .finish .halt rfl (by decide) T.cvqcPrivate1_store
  have hWidthStore : Function.update R.cvqcPrivate1_store .width [] = S.cvqcPrivate1_store := by funext k; cases k <;> rfl
  have hIndexStore : Function.update S.cvqcPrivate1_store .index [] = T.cvqcPrivate1_store := by funext k; cases k <;> rfl
  have hOutputStore : Function.update (Function.update T.cvqcPrivate1_store .reversed []) cvqcPrivate1_Stack.output
      ((T.cvqcPrivate1_store .reversed).reverse ++ T.cvqcPrivate1_store .output) = ({out := out} : cvqcPrivate1_Registers).cvqcPrivate1_store := by
    funext k
    cases k <;> simp [T, S, R, cvqcPrivate1_Registers.cvqcPrivate1_store]
  rw [hWidthStore, stepAux_jump] at hWidth
  rw [hIndexStore, stepAux_jump] at hIndex
  rw [hOutputStore] at hOutput
  simpa [R, S, T, cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_final, unary] using thenRun (thenRun (thenRun hFirst hWidth) hIndex) hOutput

private theorem cvqcPrivate1_rowsSize (w j p : ℕ) (hBound : j + p ≤ w) :
    (tup ((List.range' j p).map (rowInput w))).length ≤ (8 * w + 5) * p := by
  induction p generalizing j with
  | zero => simp [tup]
  | succ p ih =>
    have hTail := ih (j + 1) (by omega)
    have hHead : (selfDelim (rowInput w j)).length ≤ 8 * w + 5 := by
      rw [cvqcPrivate1_rowBytes]
      simp [cvqcPrivate1_fieldBytes, cvqcPrivate1_terminator, unary]
      omega
    simp only [List.range'_succ, List.map_cons, tup, List.flatMap_cons, List.length_append, Nat.mul_succ]
    exact (Nat.add_le_add hHead hTail).trans_eq (Nat.add_comm ..)

private def cvqcPrivate1_compilerRun (w : ℕ) :
    cvqcPrivate1_Run (cvqcPrivate1_initial (unary w)) (cvqcPrivate1_final (tup (rowInputs w))) (30 * (w + 1) ^ 2) := by
  let out := tup (rowInputs w)
  have hRows := cvqcPrivate1_rowsRun w 0 w [] (by omega)
  simp only [Nat.zero_add, List.append_nil, ← List.range_eq_range'] at hRows
  have hRun := thenRun (thenRun (cvqcPrivate1_initializeRun w) hRows) (cvqcPrivate1_finishRun w w out)
  have hSize : out.length ≤ (8 * w + 5) * w := by
    simpa [out, rowInputs, List.range_eq_range'] using cvqcPrivate1_rowsSize w 0 w (by omega)
  apply weaken hRun
  nlinarith

/-- Emit one addressed tuple record per unary input symbol in polynomial time. -/
theorem rowInputs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ w : ℕ, f (unary w) = tup (rowInputs w) := by
  let inp := unary
  let out := fun w : ℕ => tup (rowInputs w)
  have hClock (w : ℕ) :
      ∃ t ≤ ((inp w).length + 30) ^ 3, ∃ cf : cvqcPrivate1_Config,
        (flip bind (TM2.step cvqcPrivate1_program))^[t + 1] (some (cvqcPrivate1_initial (inp w))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out w := by
    have hLen : (inp w).length = w := by simp [inp, unary]
    have hBound : 30 * (w + 1) ^ 2 ≤ ((inp w).length + 30) ^ 3 := by
      rw [hLen, pow_succ' (w + 30) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    let h := weaken (cvqcPrivate1_compilerRun w) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp w).length + 30) ^ 3 := h.steps_le_m
    exact ⟨t, by omega, cvqcPrivate1_final (out w), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate1_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate1_program .startRows
    30 3 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro w
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate1_Stack => ([] : Str)) .input (inp w) =
          ({inp := inp w} : cvqcPrivate1_Registers).cvqcPrivate1_store := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate1_initial, cfg, hInit] using hClock w)
  exact ⟨f, hf, hs⟩

/-- The unary values of the increasing finite indices used by the quantum words. -/
theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  rw [← List.ofFn_id, List.map_ofFn, List.ofFn_eq_pmap]
  simpa only [Function.comp_apply, List.map_id, id] using
    (List.pmap_eq_map (l := List.range n) (f := id) (fun _ h => List.mem_range.mp h))

/-- The exact ticket-preparation circuit is uniformly serialized from unary precision. -/
theorem prepareCode_polytime : TicketWordAssembly.WordComputable (fun bits => prepareTicketWord (tickets bits)) := by
  obtain ⟨rows, hRows, hs⟩ := rowInputs_polytime
  obtain ⟨index, hIndex, hi⟩ := TupleFieldEmitter.extractField_polytime 1
  let gate := StringTransducers.rewriteBits [false] [false] (fun b => [b])
  have hGate : PolyTimeComputable gate := StringTransducers.rewriteBits_polytime ..
  have hRow (w j : ℕ) : gate (index (rowInput w j)) = false :: encNat j := by
    have hCode : rowInput w j = tup [unary w] ++ selfDelim (unary j) ++ [] := by simp [rowInput, tup]
    rw [hCode, hi [unary w] rfl]
    simp [gate, StringTransducers.rewriteBits, encNat, unary]
  obtain ⟨collect, hCollect, hc⟩ := StackMachineComposition.TupleMap.map_polytime (hGate.comp hIndex)
  refine ⟨collect ∘ rows, hCollect.comp hRows, fun bits _ => ?_⟩
  change collect (rows (unary bits)) = _
  rw [hs, hc, rowInputs, ← finRange_values]
  simp only [List.map_map, List.flatMap_map, Function.comp_apply, hRow, PhysicalEmitter.encodeWord,
    prepareTicketWord, ticketHadamardWord, RealInstr.embed, PhysicalEmitter.encodeGate, ticket_val]

end QSampVerif.TicketRows

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UnaryTupleArithmetic


set_option autoImplicit false

namespace QSampVerif.UnaryTupleArithmetic

open QAlgorithms.Complexity

/-- Common input convention for the wire arithmetic of a circuit generator. -/
def input {k : ℕ} (a : Fin k → ℕ) : Str :=
  tup (List.ofFn (fun i => unary (a i)))

/-- A polynomial-time string program presenting a number in unary on the
specified tuple inputs. -/
def HasProgram {k : ℕ} (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∃ p : Str → Str, PolyTimeComputable p ∧ ∀ a, p (input a) = unary (f a)

theorem constant {k : ℕ} (n : ℕ) : HasProgram (fun _ : Fin k → ℕ => n) := by
  refine ⟨StringTransducers.rewriteBits (unary n) [] (fun _ => []),
    StringTransducers.rewriteBits_polytime _ _ _, fun a => ?_⟩
  simp [StringTransducers.rewriteBits]

theorem argument {k : ℕ} (i : Fin k) : HasProgram (fun a => a i) := by
  obtain ⟨p, hp, hSpec⟩ := TupleFieldEmitter.extractField_polytime i.val
  refine ⟨p, hp, fun a => ?_⟩
  let fields := List.ofFn (fun j => unary (a j))
  have hi : i.val < fields.length := by simp [fields]
  have hBefore : (fields.take i.val).length = i.val := by simp [Nat.min_eq_left hi.le]
  have hSplit : fields = fields.take i.val ++ fields[i.val] :: fields.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  change p (tup fields) = _
  conv_lhs => rw [hSplit]
  rw [tup, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  change p (tup (fields.take i.val) ++ selfDelim fields[i.val] ++ tup (fields.drop (i.val + 1))) = _
  rw [hSpec (fields.take i.val) hBefore]
  simp [fields]

theorem add {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g) :
    HasProgram (fun a => f a + g a) := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  obtain ⟨q, hq, hqSpec⟩ := hg
  refine ⟨fun w => p w ++ q w, hp.append hq, fun a => ?_⟩
  change p (input a) ++ q (input a) = _
  rw [hpSpec, hqSpec]
  exact (List.replicate_add (f a) (g a) true).symm

private theorem cvqcPrivate2_countSeparator_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    PolyTimeComputable (fun w => f w ++ [false]) := by
  have he : StringTransducers.rewriteBits [] [false] (fun b => [b]) ∘ f = fun w => f w ++ [false] := by
    funext w
    simp [StringTransducers.rewriteBits]
  rw [← he]
  exact (StringTransducers.rewriteBits_polytime ..).comp hf

theorem sub {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g) :
    HasProgram (fun a => f a - g a) := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  obtain ⟨q, hq, hqSpec⟩ := hg
  obtain ⟨op, hOp, hSpec⟩ := UnaryClippedDifference.subtract_polytime true
  refine ⟨op ∘ (fun w => (p w ++ [false]) ++ q w), hOp.comp ((cvqcPrivate2_countSeparator_polytime hp).append hq),
    fun a => ?_⟩
  simp only [Function.comp_apply, hpSpec, hqSpec]
  exact hSpec (f a) (g a)

private theorem cvqcPrivate2_repeatUnary (a b : ℕ) :
    RepeatEmitter.repeatPayload a (unary b) = unary (a * b) := by
  exact List.flatten_replicate_replicate

theorem mul {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g) :
    HasProgram (fun a => f a * g a) := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  obtain ⟨q, hq, hqSpec⟩ := hg
  obtain ⟨op, hOp, hSpec⟩ := RepeatEmitter.repeatPayload_polytime
  refine ⟨op ∘ (fun w => (p w ++ [false]) ++ q w), hOp.comp ((cvqcPrivate2_countSeparator_polytime hp).append hq),
    fun a => ?_⟩
  simp only [Function.comp_apply, hpSpec, hqSpec]
  exact (hSpec (f a) (unary (g a))).trans (cvqcPrivate2_repeatUnary _ _)

theorem min {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g) :
    HasProgram (fun a => Min.min (f a) (g a)) := by
  have h : (fun a => f a - (f a - g a)) = fun a => Min.min (f a) (g a) := by
    funext a
    omega
  rw [← h]
  exact sub hf (sub hf hg)

theorem ifLt {k : ℕ} {f g u v : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g)
    (hu : HasProgram u) (hv : HasProgram v) : HasProgram (fun a => if f a < g a then u a else v a) := by
  let mask := fun a => Min.min 1 (g a - f a)
  have hm : HasProgram mask := min (constant 1) (sub hg hf)
  have h : (fun a => mask a * u a + (1 - mask a) * v a) = fun a => if f a < g a then u a else v a := by
    funext a
    by_cases ha : f a < g a
    · have h1 : mask a = 1 := by dsimp [mask]; omega
      simp [ha, h1]
    · have h0 : mask a = 0 := by dsimp [mask]; omega
      simp [ha, h0]
  rw [← h]
  exact add (mul hm hu) (mul (sub (constant 1) hm) hv)

/-- A fixed number of polynomial-time field encoders can be paired into a
self-delimiting tuple without changing the input. -/
theorem tuple_polytime (fs : List (Str → Str)) (hf : ∀ f ∈ fs, PolyTimeComputable f) :
    PolyTimeComputable (fun w => tup (fs.map (fun f => f w))) := by
  induction fs with
  | nil =>
    have he : StringTransducers.rewriteBits [] [] (fun _ => []) = fun _ => [] := by
      funext w
      simp [StringTransducers.rewriteBits]
    change PolyTimeComputable (fun _ => [])
    rw [← he]
    exact StringTransducers.rewriteBits_polytime ..
  | cons f fs ih =>
    have hHead := StringTransducers.selfDelim_polytime.comp (hf f (List.mem_cons_self ..))
    have hTail := ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    exact hHead.append hTail

/-- Repack a fixed tuple by evaluating one certified unary program per field. -/
theorem repack_polytime {k l : ℕ}
    (fields : Fin k → (Fin l → ℕ) → ℕ) (hFields : ∀ i, HasProgram (fields i)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ a, f (input a) = input (fun i => fields i a) := by
  choose p hp hs using hFields
  let emit := fun w => tup ((List.ofFn p).map (fun g => g w))
  have hEmit : PolyTimeComputable emit := by
    apply tuple_polytime
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact hp i
  refine ⟨emit, hEmit, fun a => ?_⟩
  change tup ((List.ofFn p).map (fun g => g (input a))) =
    tup (List.ofFn (fun i => unary (fields i a)))
  simp [List.map_ofFn, Function.comp_def, hs]

theorem reindex {k l : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : HasProgram f)
    (fields : Fin k → (Fin l → ℕ) → ℕ) (hFields : ∀ i, HasProgram (fields i)) :
    HasProgram (fun a => f (fun i => fields i a)) := by
  obtain ⟨body, hBody, hSpec⟩ := hf
  obtain ⟨emit, hEmit, he⟩ := repack_polytime fields hFields
  refine ⟨body ∘ emit, hBody.comp hEmit, fun a => ?_⟩
  change body (emit (input a)) = _
  rw [he, hSpec]

end QSampVerif.UnaryTupleArithmetic

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketTransfer


set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

private def cvqcPrivate3_distinctReport {n : ℕ} (w : List (Fin n)) (h : w.Nodup) : Fin w.length ↪ Fin n :=
  ⟨w.get, (List.nodup_iff_injective_get.mp h)⟩

theorem loadMask_at {n : ℕ} (w : List (Fin n)) (h : w.Nodup) (m : Str) (i : Fin w.length) :
    xmask w m (w.get i) = m.getD i.val false := by
  apply Bool.eq_iff_iff.mpr
  simp only [xmask, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, he, hj⟩
    have hij := (cvqcPrivate3_distinctReport w h).injective he
    simpa only [hij] using hj
  · exact fun hi => ⟨i, rfl, hi⟩

theorem loadMask_off {n : ℕ} (w : List (Fin n)) (m : Str) (i : Fin n)
    (h : ¬∃ j, w.get j = i) : xmask w m i = false := by
  have hOff (j : Fin w.length) : w.get j ≠ i := fun he => h ⟨j, he⟩
  simp [xmask]
  exact fun j he => (hOff j he).elim

def transferLayout {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j) :
    NativeWireGather.Layout m w.length w.length where
  input := result
  output := (cvqcPrivate3_distinctReport w h).trans core
  disjoint := fun i j => hd i (w.get j)
  route := some

/-- Transfer the reconstructed packet into the original prover first-round input wires.
The source register is disjoint, so it can be retained without affecting quantum data. -/
def transfer {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j) : Layered m :=
  NativeWireGather.circuit (transferLayout w h core result hd)

theorem transfer_valid {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j) :
    ∀ l ∈ transfer w h core result hd, LayerOk l := NativeWireGather.circuit_valid _

theorem transfer_numInstr_le {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j) :
    numInstr (transfer w h core result hd) ≤ w.length := NativeWireGather.circuit_numInstr_le _

/-- A fixed value on the packet bank makes the physical CNOT transfer
identical to `loadX` on prover data, with arbitrary spectator amplitudes. -/
theorem transfer_run {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j)
    (msg : Str) (ψ : QState m) (x : Qubits m) (hx : ∀ i, x (result i) = msg.getD i.val false) :
    runLayered (transfer w h core result hd) ψ x =
      loadX w msg (fun y => ψ (Steane.replaceBits core x y)) (x ∘ core) := by
  let L := transferLayout w h core result hd
  rw [transfer, NativeWireGather.run_circuit]
  unfold loadX
  apply congrArg ψ
  funext j
  by_cases hj : ∃ k, core k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    by_cases hk : ∃ i, w.get i = k
    · obtain ⟨i, rfl⟩ := hk
      change NativeWireGather.gatherBasis L x (L.output i) = xor (x (core (w.get i))) (xmask w msg (w.get i))
      rw [NativeWireGather.gatherBasis_output, loadMask_at w h msg i]
      exact congrArg (xor (x (core (w.get i)))) (hx i)
    · rw [NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨i, he⟩ => hk ⟨i, core.injective he⟩),
        loadMask_off w msg k hk, Bool.xor_false]
      rfl
  · rw [Steane.replaceBits_outside _ _ _ _ hj,
      NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨i, he⟩ => hj ⟨w.get i, he⟩)]

end QSampVerif.NativePacket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UnaryFixedDivision


set_option autoImplicit false

namespace QSampVerif.UnaryFixedDivision

open QAlgorithms.Complexity StateTransition Turing Turing.TM2
open Steane.UnaryTM2

private inductive cvqcPrivate4_Stack | input | output
  deriving DecidableEq

private instance cvqcPrivate4_instFintypeStack : Fintype cvqcPrivate4_Stack where
  elems := {.input, .output}
  complete k := by cases k <;> decide

private def cvqcPrivate4_program (quota : ℕ) : Unit → Stmt cvqcPrivate4_Stack Unit :=
  fun _ => divide .input quota [(.output, true)] () .halt

private def cvqcPrivate4_store (inp out : Str) : Stacks cvqcPrivate4_Stack
  | .input => inp
  | .output => out

private def cvqcPrivate4_final (n : ℕ) : Cfg cvqcPrivate4_Stack Unit := ⟨none, none, cvqcPrivate4_store [] (unary n)⟩

/-- Divide a unary number by a positive fixed constant. The quotient is
emitted in unary, one symbol per complete group. -/
theorem quotient_polytime (quota : ℕ) (hq : 0 < quota) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n, f (unary n) = unary (n / quota) := by
  have hClock (n : ℕ) :
      ∃ t ≤ ((unary n).length + 1) ^ 1, ∃ cf : Cfg cvqcPrivate4_Stack Unit,
        (flip bind (TM2.step (cvqcPrivate4_program quota)))^[t + 1] (some (cfg () (cvqcPrivate4_store (unary n) []))) = some cf ∧
          cf.l = none ∧ cf.stk .output = unary (n / quota) := by
    let S := cvqcPrivate4_store (unary n) []
    have hDone : deposit (List.replicate (n / quota) [(cvqcPrivate4_Stack.output, true)]).flatten
        (Function.update S cvqcPrivate4_Stack.input []) = cvqcPrivate4_store [] (unary (n / quota)) := by
      funext k
      rw [deposit_replicate_apply]
      cases k <;> simp [cvqcPrivate4_store, S, unary]
    have hRun : EvalsToInTime (TM2.step (cvqcPrivate4_program quota)) (cfg () S) (some (cvqcPrivate4_final (n / quota)))
        (n / quota + 1) := by
      have h := divideExecution (cvqcPrivate4_program quota) cvqcPrivate4_Stack.input quota [(cvqcPrivate4_Stack.output, true)] () .halt
        rfl hq (by
          intro x hx
          have he := List.mem_singleton.mp hx
          subst x
          decide) S
      have hLen : (S cvqcPrivate4_Stack.input).length = n := by simp [cvqcPrivate4_store, S, unary]
      rw [hLen, hDone] at h
      exact h
    have hp : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hx := hRun.evals_in_steps
    rw [ht] at hx
    have hb := hRun.steps_le_m
    have hb' := Nat.div_le_self n quota
    refine ⟨t, by simp [unary]; omega, cvqcPrivate4_final (n / quota), hx, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate4_Stack) (Γ := fun _ => Bool) .input .output (cvqcPrivate4_program quota) () 1 1 none
    (Equiv.refl Bool) (Equiv.refl Bool) unary (fun n => unary (n / quota)) (by
      intro n
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate4_Stack => ([] : Str)) .input (unary n) = cvqcPrivate4_store (unary n) [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock n)
  exact ⟨f, hf, hs⟩

theorem div {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : UnaryTupleArithmetic.HasProgram f) (q : ℕ) :
    UnaryTupleArithmetic.HasProgram (fun a => f a / q) := by
  by_cases hq : q = 0
  · simpa [hq] using (UnaryTupleArithmetic.constant (k := k) 0)
  · obtain ⟨p, hp, hs⟩ := quotient_polytime q (Nat.pos_of_ne_zero hq)
    obtain ⟨g, hg, hgs⟩ := hf
    exact ⟨p ∘ g, hp.comp hg, fun a => by simp [hgs, hs]⟩

theorem mod {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : UnaryTupleArithmetic.HasProgram f) (q : ℕ) :
    UnaryTupleArithmetic.HasProgram (fun a => f a % q) := by
  have he : (fun a => f a - q * (f a / q)) = fun a => f a % q := by
    funext a
    exact Nat.sub_eq_of_eq_add (Nat.mod_add_div (f a) q).symm
  rw [← he]
  exact UnaryTupleArithmetic.sub hf (UnaryTupleArithmetic.mul (UnaryTupleArithmetic.constant q) (div hf q))

end QSampVerif.UnaryFixedDivision

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketResponse


set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire)
open scoped Classical

def coreWire (n packet : ℕ) : Fin n ↪ Fin (n + packet) := Fin.castAddEmb _

def packetWire (n packet : ℕ) : Fin packet ↪ Fin (n + packet) := Fin.natAddEmb _

private theorem cvqcPrivate5_disjoint (n packet : ℕ) (i : Fin n) (j : Fin packet) :
    packetWire n packet j ≠ coreWire n packet i := by
  intro h
  have hi := i.isLt
  have he := congrArg Fin.val h
  change n + j.val = i.val at he
  omega

/-- An external classical register in a fixed assignment, tensored with an
arbitrary data state. Its wires do not participate in the first prover response. -/
noncomputable def withPacket {n packet : ℕ} (ψ : QState n) (a : Qubits packet) : QState (n + packet) :=
  fun x => if x ∘ packetWire n packet = a then ψ (x ∘ coreWire n packet) else 0

private theorem cvqcPrivate5_packetFiber {n packet : ℕ} (ψ : QState n) (a : Qubits packet) (x : Qubits (n + packet))
    (y : Qubits n) : withPacket ψ a (Steane.replaceBits (coreWire n packet) x y) =
      if x ∘ packetWire n packet = a then ψ y else 0 := by
  have hCore : Steane.replaceBits (coreWire n packet) x y ∘ coreWire n packet = y :=
    funext (Steane.replaceBits_inside _ _ _)
  have hPacket : Steane.replaceBits (coreWire n packet) x y ∘ packetWire n packet = x ∘ packetWire n packet := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, he⟩ => cvqcPrivate5_disjoint n packet i j he.symm)
  simp only [withPacket, hCore, hPacket]

theorem withPacket_embed {n packet : ℕ} (p : Layered n) (ψ : QState n) (a : Qubits packet) :
    runLayered (Steane.embedCircuit (coreWire n packet) p) (withPacket ψ a) = withPacket (runLayered p ψ) a := by
  funext x
  rw [Steane.runEmbedded_apply]
  have hf : (fun y => withPacket ψ a (Steane.replaceBits (coreWire n packet) x y)) =
      (if x ∘ packetWire n packet = a then ψ else 0) := by
    funext y
    rw [cvqcPrivate5_packetFiber]
    split <;> rfl
  rw [hf]
  unfold withPacket
  by_cases h : x ∘ packetWire n packet = a
  · simp only [if_pos h]
  · simp only [if_neg h]
    exact congrFun (Steane.runLayered_zero p) _

theorem withPacket_compute {n packet : ℕ} (p : Layered packet) (a b : Qubits packet)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b) (ψ : QState n) :
    runLayered (Steane.embedCircuit (packetWire n packet) p) (withPacket ψ a) = withPacket ψ b := by
  rw [Steane.runEmbedded_classicalFiber _ _ _ _ hp _ (fun x hx => by simp [withPacket, hx])]
  funext x
  have hPacket : Steane.replaceBits (packetWire n packet) x a ∘ packetWire n packet = a :=
    funext (Steane.replaceBits_inside _ _ _)
  have hCore : Steane.replaceBits (packetWire n packet) x a ∘ coreWire n packet = x ∘ coreWire n packet := by
    funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, he⟩ => cvqcPrivate5_disjoint n packet i j he)
  simp only [withPacket, hPacket, hCore, if_true]

private def cvqcPrivate5_splitPacket (n packet : ℕ) : Qubits (n + packet) ≃ Qubits n × Qubits packet :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

/-- Adding a fixed basis register leaves every event on the original data unchanged. -/
theorem withPacket_event {n packet : ℕ} (ψ : QState n) (a : Qubits packet) (event : Qubits n → Bool) :
    (∑ x : Qubits (n + packet), if event (x ∘ coreWire n packet) then ‖withPacket ψ a x‖ ^ 2 else 0) =
      ∑ y : Qubits n, if event y then ‖ψ y‖ ^ 2 else 0 := by
  rw [Fintype.sum_equiv (cvqcPrivate5_splitPacket n packet) _
    (fun z => if event z.1 then ‖if z.2 = a then ψ z.1 else (0 : ℂ)‖ ^ 2 else 0)
    (by intro x; rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : event y
  · simp only [if_pos h]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · simp [h]

theorem withPacket_zero (n packet : ℕ) :
    withPacket (zeroState n) (fun _ : Fin packet => false) = zeroState (n + packet) := by
  funext x
  have h : x = (fun _ => false) ↔
      (x ∘ coreWire n packet = fun _ => false) ∧ (x ∘ packetWire n packet = fun _ => false) := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨hl, hr⟩
      funext i
      exact Fin.addCases (motive := fun i => x i = false) (congrFun hl) (congrFun hr) i
  by_cases hc : x ∘ coreWire n packet = (fun _ => false) <;>
    by_cases hp : x ∘ packetWire n packet = (fun _ => false) <;> simp [withPacket, zeroState, h, hc, hp]

theorem withPacket_transfer {n packet : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (result : Fin w.length ↪ Fin packet) (msg : Str) (ψ : QState n) (a : Qubits packet)
    (ha : ∀ i, a (result i) = msg.getD i.val false) :
    runLayered (transfer w h (coreWire n packet) (result.trans (packetWire n packet))
      (fun i j => cvqcPrivate5_disjoint n packet j (result i))) (withPacket ψ a) = withPacket (loadX w msg ψ) a := by
  funext x
  let e := result.trans (packetWire n packet)
  have he (i : Fin w.length) (j : Fin n) : e i ≠ coreWire n packet j := cvqcPrivate5_disjoint n packet j (result i)
  change runLayered (transfer w h (coreWire n packet) e he) (withPacket ψ a) x = _
  by_cases hx : x ∘ packetWire n packet = a
  · have hx' (i : Fin w.length) : x (e i) = msg.getD i.val false :=
      (congrFun hx (result i)).trans (ha i)
    rw [transfer_run w h (coreWire n packet) e he msg (withPacket ψ a) x hx']
    have hf : (fun y => withPacket ψ a (Steane.replaceBits (coreWire n packet) x y)) = ψ := by
      funext y
      rw [cvqcPrivate5_packetFiber, if_pos hx]
    rw [hf]
    simp only [withPacket, if_pos hx]
  · let L := transferLayout w h (coreWire n packet) e he
    have hPreserve : NativeWireGather.gatherBasis L x ∘ packetWire n packet = x ∘ packetWire n packet := by
      funext j
      exact NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨i, he⟩ => cvqcPrivate5_disjoint n packet (w.get i) j he.symm)
    change runLayered (NativeWireGather.circuit L) (withPacket ψ a) x = _
    rw [NativeWireGather.run_circuit]
    simp only [withPacket, hPreserve, if_neg hx]

private theorem cvqcPrivate5_layered_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

/-- Reconstruct the native input and execute the original prover circuit.
The packet and its classical scratch occupy a separate bank throughout. -/
def response {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup) (keyCap cipherCap : ℕ) :
    Layered (n + width keyCap cipherCap first.inW.length) :=
  let m := width keyCap cipherCap first.inW.length
  let O := outputWire keyCap cipherCap first.inW.length
  Steane.embedCircuit (packetWire n m) (circuit keyCap cipherCap first.inW.length) ++
    transfer first.inW hIn (coreWire n m) (O.trans (packetWire n m)) (fun i j => cvqcPrivate5_disjoint n m j (O i)) ++
    Steane.embedCircuit (coreWire n m) first.circ

theorem response_numInstr_le {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup) (keyCap cipherCap : ℕ) :
    numInstr (response first hIn keyCap cipherCap) ≤
      (keyCap + 1) * (cipherCap + 1) * (first.inW.length * 1902058) + first.inW.length + numInstr first.circ := by
  let m := width keyCap cipherCap first.inW.length
  let o := outputWire keyCap cipherCap first.inW.length
  have hMove := transfer_numInstr_le first.inW hIn (coreWire n m) (o.trans (packetWire n m))
    (fun i j => cvqcPrivate5_disjoint n m j (o i))
  have hCircuit := circuit_numInstr_le keyCap cipherCap first.inW.length
  have hApp {d : ℕ} (u v : Layered d) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  simp only [response, hApp, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (Nat.add_le_add hCircuit hMove) le_rfl

theorem response_run {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup) {keyCap cipherCap : ℕ}
    (ψ : QState n) (ek ct : Str) (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap)
    (x : Qubits (width keyCap cipherCap first.inW.length))
    (hInput : x ∘ inputWire keyCap cipherCap first.inW.length = inputWord keyCap cipherCap ek ct)
    (hRecords : ∀ i j, x ((Fin.natAddEmb (inputs keyCap cipherCap))
      (recordWire first.inW.length first.inW.length 5 i j)) = false)
    (hClean : ¬NativeProgramInterpreter.dirty (x ∘ Fin.natAddEmb (inputs keyCap cipherCap)))
    (hZero : ∀ i, x (outputWire keyCap cipherCap first.inW.length i) = false) :
    let bank := Steane.replaceBits (outputWire keyCap cipherCap first.inW.length) x
      (fun i => (padEnc (tup [ek, ct])).getD i.val false)
    runLayered (response first hIn keyCap cipherCap) (withPacket ψ x) =
      withPacket (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ)) bank := by
  dsimp only [response]
  rw [cvqcPrivate5_layered_append, cvqcPrivate5_layered_append]
  have hc := run_basis hs ht x hInput hRecords hClean
  simp only [hZero, Bool.false_xor] at hc
  rw [withPacket_compute _ _ _ hc, withPacket_transfer _ _ _ (padEnc (tup [ek, ct])) _ _
    (fun i => Steane.replaceBits_inside _ _ _ i), withPacket_embed]

end QSampVerif.NativePacket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeGroupedOr


set_option autoImplicit false

namespace QSampVerif.NativeGroupedOr

open QAlgorithms QAlgorithms.Complexity

/-- Reversible loading uses disjoint core, read-only input, and reusable scratch wires. -/
structure Layout (n core input : ℕ) where
  coreWire : Fin core ↪ Fin n
  inputWire : Fin input ↪ Fin n
  scratchWire : Fin (input + 4) ↪ Fin n
  input_ne_core : ∀ i j, inputWire i ≠ coreWire j
  input_ne_scratch : ∀ i j, inputWire i ≠ scratchWire j
  core_ne_scratch : ∀ i j, coreWire i ≠ scratchWire j

/-- The reversible loader is initialized with a zero scratch bank. -/
def Clean {n c k : ℕ} (L : Layout n c k) (ψ : QState n) : Prop :=
  ∀ x j, x (L.scratchWire j) = true → ψ x = 0

private def cvqcPrivate6_sources {c : ℕ} (w : List (Fin c)) (i : Fin c) : List (Fin w.length) :=
  (List.finRange w.length).filter fun j => decide (w.get j = i)

private theorem cvqcPrivate6_sources_length {c : ℕ} (w : List (Fin c)) (i : Fin c) :
    (cvqcPrivate6_sources w i).length ≤ w.length := by
  simpa [cvqcPrivate6_sources] using List.length_filter_le (fun j => decide (w.get j = i)) (List.finRange w.length)

private def cvqcPrivate6_groupPattern {n c : ℕ} {w : List (Fin c)}
    (L : Layout n c w.length) (i : Fin c) : List (Fin n × Bool) :=
  (cvqcPrivate6_sources w i).map fun j => (L.inputWire j, false)

private def cvqcPrivate6_groupLayout {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) : NativeLiteralMatch.Layout n where
  pattern := cvqcPrivate6_groupPattern L i
  target := L.coreWire i
  zero := L.scratchWire ⟨w.length + 2, by omega⟩
  borrow := L.scratchWire ⟨w.length + 3, by omega⟩
  flags := (Fin.castLEEmb (show ((cvqcPrivate6_groupPattern L i ++ [(L.coreWire i, true)]).length + 1) ≤ w.length + 4 by
    have hl := cvqcPrivate6_sources_length w i
    simp [cvqcPrivate6_groupPattern]
    omega)).trans L.scratchWire
  zero_ne_borrow := by
    intro h
    have he := congrArg Fin.val (L.scratchWire.injective h)
    change w.length + 2 = w.length + 3 at he
    omega
  flags_ne_zero := by
    intro j h
    have he := congrArg Fin.val (L.scratchWire.injective h)
    change j.val = w.length + 2 at he
    have hj := j.isLt
    have hl := cvqcPrivate6_sources_length w i
    simp [cvqcPrivate6_groupPattern] at hj
    omega
  flags_ne_borrow := by
    intro j h
    have he := congrArg Fin.val (L.scratchWire.injective h)
    change j.val = w.length + 3 at he
    have hj := j.isLt
    have hl := cvqcPrivate6_sources_length w i
    simp [cvqcPrivate6_groupPattern] at hj
    omega
  data_ne_zero := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton, cvqcPrivate6_groupPattern, List.mem_map] at ht
    obtain ⟨j, _, rfl⟩ | rfl := ht
    · exact L.input_ne_scratch j _
    · exact L.core_ne_scratch i _
  data_ne_borrow := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton, cvqcPrivate6_groupPattern, List.mem_map] at ht
    obtain ⟨j, _, rfl⟩ | rfl := ht
    · exact L.input_ne_scratch j _
    · exact L.core_ne_scratch i _
  data_ne_flags := by
    intro t ht j
    simp only [List.mem_append, List.mem_singleton, cvqcPrivate6_groupPattern, List.mem_map] at ht
    obtain ⟨r, _, rfl⟩ | rfl := ht
    · exact L.input_ne_scratch r _
    · exact L.core_ne_scratch i _
  pattern_ne_target := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact L.input_ne_core j i

/-- The OR of the source bits routed to one destination. -/
def groupBit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length) (x : Qubits n)
    (i : Fin c) : Bool :=
  (List.finRange w.length).any fun j => decide (w.get j = i) && x (L.inputWire j)

private theorem cvqcPrivate6_groupMatches {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (x : Qubits n) (i : Fin c) :
    NativeLiteralMatch.patternMatches (cvqcPrivate6_groupLayout w L i) x = !(groupBit w L x i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [NativeLiteralMatch.patternMatches, cvqcPrivate6_groupLayout, cvqcPrivate6_groupPattern, List.all_map,
    List.all_eq_true, cvqcPrivate6_sources, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Function.comp_apply, beq_iff_eq, Bool.not_eq_true', groupBit, List.any_eq_false,
    Bool.and_eq_true, true_implies]
  constructor
  · intro h j hj
    exact Bool.false_ne_true ((h j hj.1).symm.trans hj.2)
  · intro h j hj
    cases hx : x (L.inputWire j) with
    | false => rfl
    | true => exact (h j ⟨hj, hx⟩).elim

private theorem cvqcPrivate6_layered_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private theorem cvqcPrivate6_numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private theorem cvqcPrivate6_apply_x {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.x i).apply ψ x = ψ (Function.update x i (!x i)) := by
  cases hi : x i <;> simp [Instr.apply, apply1, xMat, hi]

/-- One OR-controlled flip, using X followed by a flip on the all-false pattern. -/
def groupCircuit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) : Layered n :=
  [[.x (L.coreWire i)]] ++ NativeLiteralMatch.circuit (cvqcPrivate6_groupLayout w L i)

/-- Executing one group updates only its destination and exactly realizes its OR, coherently. -/
theorem run_groupCircuit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) (ψ : QState n) (hClean : Clean L ψ) (x : Qubits n) :
    runLayered (groupCircuit w L i) ψ x =
      ψ (Function.update x (L.coreWire i) (xor (x (L.coreWire i)) (groupBit w L x i))) := by
  have hxclean : ∀ y, NativeLiteralMatch.dirty (cvqcPrivate6_groupLayout w L i) y →
      (Instr.x (L.coreWire i)).apply ψ y = 0 := by
    intro y hy
    rw [cvqcPrivate6_apply_x]
    obtain hz | ⟨j, hj⟩ := hy
    · apply hClean _ ⟨w.length + 2, by omega⟩
      rwa [Function.update_of_ne (L.core_ne_scratch i _).symm]
    · let s : Fin (w.length + 4) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by
        have hl := cvqcPrivate6_sources_length w i
        change (cvqcPrivate6_groupPattern L i ++ [(L.coreWire i, true)]).length + 1 ≤ _
        simp [cvqcPrivate6_groupPattern]
        omega)⟩
      apply hClean _ s
      rwa [Function.update_of_ne (L.core_ne_scratch i _).symm]
  rw [groupCircuit, cvqcPrivate6_layered_append]
  change runLayered (NativeLiteralMatch.circuit (cvqcPrivate6_groupLayout w L i))
    ((Instr.x (L.coreWire i)).apply ψ) x = _
  rw [NativeLiteralMatch.run_circuit _ _ hxclean, cvqcPrivate6_apply_x, cvqcPrivate6_groupMatches]
  let t := L.coreWire i
  let bit := groupBit w L x i
  change ψ (Function.update (Function.update x t (xor (x t) (!bit))) t
      (!(Function.update x t (xor (x t) (!bit)) t))) =
    ψ (Function.update x t (xor (x t) bit))
  rw [Function.update_self, Function.update_idem]
  congr 1
  cases x t <;> cases bit <;> rfl

theorem groupCircuit_clean {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) (ψ : QState n) (hClean : Clean L ψ) :
    Clean L (runLayered (groupCircuit w L i) ψ) := by
  intro x j hj
  rw [run_groupCircuit w L i ψ hClean]
  apply hClean _ j
  rwa [Function.update_of_ne (L.core_ne_scratch i j).symm]

set_option maxHeartbeats 1000000 in
theorem groupCircuit_numInstr_le {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (i : Fin c) :
    numInstr (groupCircuit w L i) ≤ 3 + 35 * (126 * (w.length + 1) + 92) := by
  have hp := NativeLiteralMatch.circuit_numInstr_le (cvqcPrivate6_groupLayout w L i)
  have hPat : (cvqcPrivate6_groupLayout w L i).pattern.length = (cvqcPrivate6_sources w i).length := by
    simp only [cvqcPrivate6_groupLayout, cvqcPrivate6_groupPattern, List.length_map]
  rw [hPat] at hp
  have hl := cvqcPrivate6_sources_length w i
  simp only [groupCircuit, cvqcPrivate6_numInstr_append]
  have hX : numInstr ([[.x (L.coreWire i)]] : Layered n) = 1 := rfl
  rw [hX]
  exact (Nat.add_le_add_left hp 1).trans (by omega)

private def cvqcPrivate6_groups {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) : Layered n :=
  active.flatMap (groupCircuit w L)

/-- Visit every destination in the routing list once and reuse the same workspace. -/
def circuit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length) : Layered n :=
  cvqcPrivate6_groups w L w.dedup

private noncomputable def cvqcPrivate6_groupBasis {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (x : Qubits n) : Qubits n :=
  Steane.replaceBits L.coreWire x fun i =>
    xor (x (L.coreWire i)) (decide (i ∈ active) && groupBit w L x i)

private theorem cvqcPrivate6_groupBasis_off {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (x : Qubits n) (j : Fin n) (hj : ¬∃ i, L.coreWire i = j) :
    cvqcPrivate6_groupBasis w L active x j = x j :=
  Steane.replaceBits_outside _ _ _ _ hj

private theorem cvqcPrivate6_groupBasis_at {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (x : Qubits n) (i : Fin c) :
    cvqcPrivate6_groupBasis w L active x (L.coreWire i) =
      xor (x (L.coreWire i)) (decide (i ∈ active) && groupBit w L x i) :=
  Steane.replaceBits_inside _ _ _ i

private theorem cvqcPrivate6_groupBit_groupBasis {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (x : Qubits n) (i : Fin c) :
    groupBit w L (cvqcPrivate6_groupBasis w L active x) i = groupBit w L x i := by
  unfold groupBit
  congr 1
  funext j
  rw [cvqcPrivate6_groupBasis_off w L active x (L.inputWire j) (fun ⟨a, ha⟩ => L.input_ne_core j a ha.symm)]

private theorem cvqcPrivate6_run_groups {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) (hDistinct : active.Nodup)
    (ψ : QState n) (hClean : Clean L ψ) (x : Qubits n) :
    runLayered (cvqcPrivate6_groups w L active) ψ x = ψ (cvqcPrivate6_groupBasis w L active x) := by
  induction active generalizing ψ with
  | nil =>
    change ψ x = ψ (cvqcPrivate6_groupBasis w L [] x)
    congr 1
    funext j
    by_cases hj : ∃ i, L.coreWire i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [cvqcPrivate6_groupBasis_at, List.not_mem_nil, decide_false, Bool.false_and, Bool.xor_false]
    · exact (cvqcPrivate6_groupBasis_off w L [] x j hj).symm
  | cons i active ih =>
    have hs := List.nodup_cons.mp hDistinct
    simp only [cvqcPrivate6_groups, List.flatMap_cons, cvqcPrivate6_layered_append]
    change runLayered (cvqcPrivate6_groups w L active) (runLayered (groupCircuit w L i) ψ) x = _
    rw [ih hs.2 _ (groupCircuit_clean w L i ψ hClean), run_groupCircuit w L i ψ hClean,
      cvqcPrivate6_groupBit_groupBasis]
    congr 1
    funext j
    by_cases hj : ∃ a, L.coreWire a = j
    · obtain ⟨a, rfl⟩ := hj
      by_cases ha : a = i
      · subst a
        rw [Function.update_self]
        simp [cvqcPrivate6_groupBasis_at, hs.1]
      · rw [Function.update_of_ne (fun h => ha (L.coreWire.injective h))]
        simp [cvqcPrivate6_groupBasis_at, ha]
    · rw [Function.update_of_ne (fun h => hj ⟨i, h.symm⟩),
        cvqcPrivate6_groupBasis_off w L active x j hj, cvqcPrivate6_groupBasis_off w L (i :: active) x j hj]

/-- All groups restore the scratch bank, including when the inputs are in superposition. -/
theorem circuit_clean {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (ψ : QState n) (hClean : Clean L ψ) : Clean L (runLayered (circuit w L) ψ) := by
  intro x j hj
  rw [circuit, cvqcPrivate6_run_groups w L _ (List.nodup_dedup _) ψ hClean]
  apply hClean _ j
  rwa [cvqcPrivate6_groupBasis_off w L _ x _ (fun ⟨i, hi⟩ => L.core_ne_scratch i j hi)]

private theorem cvqcPrivate6_groupBit_xmask {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (msg : Str) (x : Qubits n) (hInput : ∀ j, x (L.inputWire j) = msg.getD j.val false) (i : Fin c) :
    groupBit w L x i = xmask w msg i := by
  simp only [groupBit, xmask, hInput]

private theorem cvqcPrivate6_basis_eq_load {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (msg : Str) (x : Qubits n) (hInput : ∀ j, x (L.inputWire j) = msg.getD j.val false) :
    cvqcPrivate6_groupBasis w L w.dedup x =
      Steane.replaceBits L.coreWire x (fun i => xor (x (L.coreWire i)) (xmask w msg i)) := by
  funext j
  by_cases hj : ∃ i, L.coreWire i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [cvqcPrivate6_groupBasis_at, Steane.replaceBits_inside, cvqcPrivate6_groupBit_xmask w L msg x hInput]
    by_cases hi : i ∈ w
    · simp [hi]
    · have hMask := NativePacket.loadMask_off w msg i (fun ⟨a, ha⟩ => hi (ha ▸ List.get_mem w a))
      simp [hMask]
  · rw [cvqcPrivate6_groupBasis_off w L _ x _ hj, Steane.replaceBits_outside _ _ _ _ hj]

/-- On a fixed input fiber, the ambient circuit acts by exactly the prover's `loadX` rule.
The formula allows arbitrary entanglement with spectator wires. -/
theorem run_circuit {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (msg : Str) (ψ : QState n) (hClean : Clean L ψ) (x : Qubits n)
    (hInput : ∀ j, x (L.inputWire j) = msg.getD j.val false) :
    runLayered (circuit w L) ψ x =
      loadX w msg (fun y => ψ (Steane.replaceBits L.coreWire x y)) (x ∘ L.coreWire) := by
  rw [circuit, cvqcPrivate6_run_groups w L _ (List.nodup_dedup _) ψ hClean, cvqcPrivate6_basis_eq_load w L msg x hInput]
  rfl

private theorem cvqcPrivate6_groups_numInstr_le {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length)
    (active : List (Fin c)) :
    numInstr (cvqcPrivate6_groups w L active) ≤ active.length * (3 + 35 * (126 * (w.length + 1) + 92)) := by
  induction active with
  | nil => simp [cvqcPrivate6_groups, numInstr]
  | cons i active ih =>
    change numInstr (groupCircuit w L i ++ cvqcPrivate6_groups w L active) ≤ _
    rw [cvqcPrivate6_numInstr_append, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (active.length * _) _]
    exact Nat.add_le_add (groupCircuit_numInstr_le w L i) ih

/-- The native instruction count is quadratic in the original routing length,
with only `w.length + 4` reusable scratch wires. -/
theorem circuit_numInstr_le {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length) :
    numInstr (circuit w L) ≤ w.length * (3 + 35 * (126 * (w.length + 1) + 92)) :=
  (cvqcPrivate6_groups_numInstr_le w L w.dedup).trans
    (Nat.mul_le_mul_right _ (List.dedup_sublist w).length_le)

theorem circuit_valid {n c : ℕ} (w : List (Fin c)) (L : Layout n c w.length) :
    ∀ l ∈ circuit w L, LayerOk l := by
  intro l hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  rcases List.mem_append.mp hi with h | h
  · obtain rfl := List.mem_singleton.mp h
    simp [LayerOk]
  · exact NativeLiteralMatch.circuit_valid _ _ h

/-- Place the original data in the core and the loader's input and scratch in a packet bank. -/
def packetLayout {n packet k : ℕ}
    (input : Fin k ↪ Fin packet) (scratch : Fin (k + 4) ↪ Fin packet)
    (hSep : ∀ i j, input i ≠ scratch j) : Layout (n + packet) n k where
  coreWire := NativePacket.coreWire n packet
  inputWire := input.trans (NativePacket.packetWire n packet)
  scratchWire := scratch.trans (NativePacket.packetWire n packet)
  input_ne_core := by
    intro i j h
    have he := congrArg Fin.val h
    change n + (input i).val = j.val at he
    have hj := j.isLt
    omega
  input_ne_scratch := fun i j h => hSep i j ((NativePacket.packetWire n packet).injective h)
  core_ne_scratch := by
    intro i j h
    have he := congrArg Fin.val h
    change i.val = n + (scratch j).val at he
    have hi := i.isLt
    omega

/-- A packet storing the classical source word remains exactly intact after the OR loader.
The data is changed by the original `loadX`, including repeated destinations. -/
theorem withPacket_run {n packet : ℕ} (w : List (Fin n))
    (input : Fin w.length ↪ Fin packet) (scratch : Fin (w.length + 4) ↪ Fin packet)
    (hSep : ∀ i j, input i ≠ scratch j) (msg : Str) (ψ : QState n)
    (a : Qubits packet) (hInput : ∀ i, a (input i) = msg.getD i.val false)
    (hScratch : ∀ j, a (scratch j) = false) :
    runLayered (circuit w (packetLayout input scratch hSep)) (NativePacket.withPacket ψ a) =
      NativePacket.withPacket (loadX w msg ψ) a := by
  let L : Layout (n + packet) n w.length := packetLayout input scratch hSep
  change runLayered (circuit w L) (NativePacket.withPacket ψ a) = _
  have hClean : Clean L (NativePacket.withPacket ψ a) := by
    intro x j hj
    unfold NativePacket.withPacket
    rw [if_neg]
    intro hx
    have he : x (L.scratchWire j) = a (scratch j) := congrFun hx (scratch j)
    rw [hScratch, hj] at he
    contradiction
  funext x
  rw [circuit, cvqcPrivate6_run_groups w L _ (List.nodup_dedup _) _ hClean]
  have hPreserve : cvqcPrivate6_groupBasis w L w.dedup x ∘ NativePacket.packetWire n packet =
      x ∘ NativePacket.packetWire n packet := by
    funext j
    apply cvqcPrivate6_groupBasis_off
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val = n + j.val at he
    have hi' := i.isLt
    omega
  simp only [NativePacket.withPacket, hPreserve]
  by_cases hx : x ∘ NativePacket.packetWire n packet = a
  · simp only [if_pos hx]
    have hi' : ∀ j, x (L.inputWire j) = msg.getD j.val false :=
      fun j => (congrFun hx (input j)).trans (hInput j)
    rw [cvqcPrivate6_basis_eq_load w L msg x hi']
    simp only [loadX]
    apply congrArg ψ
    funext i
    exact Steane.replaceBits_inside _ _ _ i
  · simp only [if_neg hx]

end QSampVerif.NativeGroupedOr

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_COCircuitInputLoading


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution
open scoped Classical

noncomputable section

/-- Initialize the auxiliary data in the first wires and keep all classical
and work inputs at zero. -/
def auxiliarySeed {k n : ℕ} (hFit : k ≤ n) (ψ : QState k) : QState n :=
  fun x => if ∀ j : Fin n, k ≤ j.val → x j = false then ψ (x ∘ Fin.castLEEmb hFit) else 0

private theorem cvqcPrivate7_xor_false_iff (x y : Bool) : xor x y = false ↔ x = y := by
  cases x <;> cases y <;> decide

/-- The full joint input in QFHE correctness is exactly the loader applied to
the auxiliary state with the rest of the circuit initialized to zero. -/
theorem initIdeal_eq_loadX (C : COCircuit) (hC : C.Valid) (msg : Str) {r : ℕ} (ψ : JVec C.k r) (ref : Qubits r) :
    (fun x => initIdeal C msg ψ (x, ref)) =
      loadX C.inW msg (auxiliarySeed hC.1 (fun a => ψ (a, ref))) := by
  let input : Fin C.inW.length ↪ Fin C.N := ⟨C.inW.get, List.nodup_iff_injective_get.mp hC.2.1⟩
  funext x
  let mask := Steane.replaceBits input (fun _ => false) (fun j => msg.getD j.val false)
  let y : Qubits C.N := fun j => xor (x j) (mask j)
  unfold loadX
  have hList : List.ofFn input = C.inW := List.ofFn_get C.inW
  have hm : xmask C.inW msg = mask := hList ▸ Padded.xmask_ofFn input msg
  rw [hm]
  have hAux (i : Fin C.k) : y (Fin.castLEEmb hC.1 i) = x (Fin.castLEEmb hC.1 i) := by
    have hOff : ¬∃ j, input j = Fin.castLEEmb hC.1 i := by
      rintro ⟨j, hj⟩
      have hf := hC.2.2.1 (input j) (List.get_mem _ _)
      rw [hj] at hf
      change C.k ≤ i.val at hf
      have hi := i.isLt
      omega
    have hz : mask (Fin.castLEEmb hC.1 i) = false := Steane.replaceBits_outside _ _ _ _ hOff
    change xor (x (Fin.castLEEmb hC.1 i)) (mask (Fin.castLEEmb hC.1 i)) = _
    rw [hz, Bool.xor_false]
  have hSelected (i : Fin C.inW.length) : y (input i) = xor (x (input i)) (msg.getD i.val false) := by
    unfold y
    rw [show mask (input i) = msg.getD i.val false from Steane.replaceBits_inside _ _ _ _]
  have hOther (i : Fin C.N) (hi : i ∉ C.inW) : y i = x i := by
    have hz : mask i = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => hi (hj ▸ List.get_mem C.inW j))
    change xor (x i) (mask i) = _
    rw [hz, Bool.xor_false]
  have hReady :
      ((∀ j : Fin C.inW.length, x (C.inW.get j) = msg.getD j.val false) ∧
        (∀ i : Fin C.N, C.k ≤ i.val → i ∉ C.inW → x i = false)) ↔
          (∀ i : Fin C.N, C.k ≤ i.val → y i = false) := by
    constructor
    · rintro ⟨hInput, hRest⟩ i hi
      by_cases hMem : i ∈ C.inW
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hMem
        change y (input j) = false
        rw [hSelected]
        exact (cvqcPrivate7_xor_false_iff _ _).mpr (hInput j)
      · exact (hOther i hMem).trans (hRest i hi hMem)
    · intro hz
      refine ⟨fun j => ?_, fun i hi hn => (hOther i hn).symm.trans (hz i hi)⟩
      have hh := hz (input j) (hC.2.2.1 _ (List.get_mem C.inW j))
      rw [hSelected] at hh
      exact (cvqcPrivate7_xor_false_iff _ _).mp hh
  change initIdeal C msg ψ (x, ref) = auxiliarySeed hC.1 (fun a => ψ (a, ref)) y
  unfold initIdeal auxiliarySeed
  rw [dif_pos hC.1]
  apply if_congr hReady _ rfl
  exact congrArg (fun a => ψ (a, ref)) (funext fun i => (hAux i).symm)

/-- Restrict a message loader to a prefix of the ordered input bank whenever
the raw message fits entirely in that prefix. -/
theorem loadX_prefix {a m k : ℕ} (e : Fin a ↪ Fin m) (h : k ≤ a)
    (msg : Str) (hMsg : msg.length ≤ k) (ψ : QState m) :
    loadX (List.ofFn ((Fin.castLEEmb h).trans e)) msg ψ = loadX (List.ofFn e) msg ψ := by
  have hMask : xmask (List.ofFn ((Fin.castLEEmb h).trans e)) msg = xmask (List.ofFn e) msg := by
    rw [Padded.xmask_ofFn, Padded.xmask_ofFn]
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [Steane.replaceBits_inside]
      by_cases hJ : j.val < k
      · let l : Fin k := ⟨j.val, hJ⟩
        have he : Fin.castLEEmb h l = j := Fin.ext rfl
        conv_lhs => rw [← he]
        exact Steane.replaceBits_inside _ _ _ _
      · have hOut : ¬∃ l, ((Fin.castLEEmb h).trans e) l = e j := by
          rintro ⟨l, hl⟩
          have he := congrArg Fin.val (e.injective hl)
          change l.val = j.val at he
          have hL := l.isLt
          omega
        rw [Steane.replaceBits_outside _ _ _ _ hOut, List.getD_eq_default _ _ (by omega)]
    · have hOff : ¬∃ j, ((Fin.castLEEmb h).trans e) j = i := fun ⟨j, hj⟩ => hi ⟨Fin.castLEEmb h j, hj⟩
      rw [Steane.replaceBits_outside _ _ _ _ hOff, Steane.replaceBits_outside _ _ _ _ hi]
  unfold loadX
  rw [hMask]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UnaryVariableDivision


set_option autoImplicit false

namespace QSampVerif.UnaryVariableDivision

open QAlgorithms.Complexity TicketWordAssembly
open StateTransition Turing Turing.TM2
open Steane.UnaryTM2

private inductive cvqcPrivate8_Stack | input | numerator | used | output
  deriving DecidableEq

private instance cvqcPrivate8_instFintypeStack : Fintype cvqcPrivate8_Stack where
  elems := {.input, .numerator, .used, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate8_Label | load | guard | take | restore
  deriving DecidableEq

private instance cvqcPrivate8_instFintypeLabel : Fintype cvqcPrivate8_Label where
  elems := {.load, .guard, .take, .restore}
  complete k := by cases k <;> decide

private def cvqcPrivate8_program : cvqcPrivate8_Label → Stmt cvqcPrivate8_Stack cvqcPrivate8_Label
  | .load => scanUnary .input [(.numerator, true)] .load (jump .guard)
  | .guard => onPop .input (fun _ => write [(.input, true)] (jump .take)) .halt
  | .take => onPop .input
      (fun _ => onPop .numerator (fun _ => write [(.used, true)] (jump .take)) .halt)
      (write [(.output, true)] (jump .restore))
  | .restore => sweep .used (fun _ => [(.input, true)]) .restore (jump .take)

private abbrev cvqcPrivate8_Config := Cfg cvqcPrivate8_Stack cvqcPrivate8_Label
private abbrev cvqcPrivate8_Run (a b : cvqcPrivate8_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate8_program) a (some b) t

private def cvqcPrivate8_store (input numerator used output : Str) : Stacks cvqcPrivate8_Stack
  | .input => input
  | .numerator => numerator
  | .used => used
  | .output => output

private def cvqcPrivate8_start (a b : ℕ) : cvqcPrivate8_Config := cfg .load (cvqcPrivate8_store (encNat a ++ unary b) [] [] [])
private def cvqcPrivate8_live (label : cvqcPrivate8_Label) (quota numerator used output : ℕ) : cvqcPrivate8_Config :=
  cfg label (cvqcPrivate8_store (unary quota) (unary numerator) (unary used) (unary output))
private def cvqcPrivate8_done (quota numerator used output : ℕ) : cvqcPrivate8_Config :=
  ⟨none, none, cvqcPrivate8_store (unary quota) (unary numerator) (unary used) (unary output)⟩

private def cvqcPrivate8_loadRun (a b : ℕ) : cvqcPrivate8_Run (cvqcPrivate8_start a b) (cvqcPrivate8_live .guard b a 0 0) (a + 1) := by
  let s := cvqcPrivate8_store (encNat a ++ unary b) [] [] []
  have he := scanUnaryExecution cvqcPrivate8_program cvqcPrivate8_Stack.input [(cvqcPrivate8_Stack.numerator, true)] .load (jump .guard)
    rfl (by decide) s a (unary b) (by simp [s, cvqcPrivate8_store, encNat])
  rw [stepAux_jump] at he
  have hStore : deposit (List.replicate a [(cvqcPrivate8_Stack.numerator, true)]).flatten
      (Function.update s cvqcPrivate8_Stack.input (unary b)) = cvqcPrivate8_store (unary b) (unary a) [] [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [s, cvqcPrivate8_store, unary]
  rw [hStore] at he
  exact he

private def cvqcPrivate8_guardRun (q a : ℕ) : cvqcPrivate8_Run (cvqcPrivate8_live .guard (q + 1) a 0 0) (cvqcPrivate8_live .take (q + 1) a 0 0) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate8_program .guard) none _) = _
  rw [cvqcPrivate8_program, stepAux_onPop]
  simp [cvqcPrivate8_live, cvqcPrivate8_store, unary, List.replicate_succ, stepAux_write, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def cvqcPrivate8_guardZeroRun (a : ℕ) : cvqcPrivate8_Run (cvqcPrivate8_live .guard 0 a 0 0) (cvqcPrivate8_done 0 a 0 0) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate8_program .guard) none _) = _
  rw [cvqcPrivate8_program, stepAux_onPop]
  rfl

private def cvqcPrivate8_takePair (q a u o : ℕ) :
    cvqcPrivate8_Run (cvqcPrivate8_live .take (q + 1) (a + 1) u o) (cvqcPrivate8_live .take q a (u + 1) o) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate8_program .take) none _) = _
  rw [cvqcPrivate8_program, stepAux_onPop]
  simp [cvqcPrivate8_live, cvqcPrivate8_store, unary, List.replicate_succ, stepAux_onPop, stepAux_write, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def cvqcPrivate8_takePairs (q a u o count : ℕ) :
    cvqcPrivate8_Run (cvqcPrivate8_live .take (q + count) (a + count) u o) (cvqcPrivate8_live .take q a (u + count) o) count := by
  induction count generalizing u with
  | zero => simp only [Nat.add_zero]; exact EvalsToInTime.refl _ _
  | succ t ih =>
    have h := thenRun (cvqcPrivate8_takePair (q + t) (a + t) u o) (ih (u + 1))
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1] using h

private def cvqcPrivate8_takeEnded (q u o : ℕ) :
    cvqcPrivate8_Run (cvqcPrivate8_live .take (q + 1) 0 u o) (cvqcPrivate8_done q 0 u o) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate8_program .take) none _) = _
  rw [cvqcPrivate8_program, stepAux_onPop]
  simp [cvqcPrivate8_done, cvqcPrivate8_store, unary, List.replicate_succ, stepAux_onPop]
  funext k
  cases k <;> rfl

private def cvqcPrivate8_groupOutput (a u o : ℕ) :
    cvqcPrivate8_Run (cvqcPrivate8_live .take 0 a u o) (cvqcPrivate8_live .restore 0 a u (o + 1)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate8_program .take) none _) = _
  rw [cvqcPrivate8_program, stepAux_onPop]
  simp [cvqcPrivate8_live, cvqcPrivate8_store, unary, List.replicate_succ, stepAux_write, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def cvqcPrivate8_restoreRun (a u o : ℕ) :
    cvqcPrivate8_Run (cvqcPrivate8_live .restore 0 a u o) (cvqcPrivate8_live .take u a 0 o) (u + 1) := by
  let s := cvqcPrivate8_store [] (unary a) (unary u) (unary o)
  have h := sweepExecution cvqcPrivate8_program cvqcPrivate8_Stack.used (fun _ => [(cvqcPrivate8_Stack.input, true)]) .restore (jump .take)
    rfl (by intro b w hw; simp at hw; rcases hw with rfl; decide) s
  rw [stepAux_jump] at h
  have hStore : deposit ((s cvqcPrivate8_Stack.used).flatMap (fun _ => [(cvqcPrivate8_Stack.input, true)]))
      (Function.update s cvqcPrivate8_Stack.used []) = cvqcPrivate8_store (unary u) (unary a) [] (unary o) := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [s, cvqcPrivate8_store, unary, List.flatMap_replicate]
  have hLen : (s cvqcPrivate8_Stack.used).length + 1 = u + 1 := by simp [s, cvqcPrivate8_store, unary]
  rw [hLen, hStore] at h
  exact h

private def cvqcPrivate8_oneGroupRun (b a o : ℕ) :
    cvqcPrivate8_Run (cvqcPrivate8_live .take b (a + b) 0 o) (cvqcPrivate8_live .take b a 0 (o + 1)) (2 * b + 2) := by
  have hPair : cvqcPrivate8_Run (cvqcPrivate8_live .take b (a + b) 0 o) (cvqcPrivate8_live .take 0 a b o) b := by
    simpa only [Nat.zero_add] using cvqcPrivate8_takePairs 0 a 0 o b
  have h := thenRun (thenRun hPair (cvqcPrivate8_groupOutput a b o)) (cvqcPrivate8_restoreRun a b (o + 1))
  convert h using 1 <;> omega

private theorem cvqcPrivate8_divideRun (b : ℕ) (hb : 0 < b) (a o : ℕ) :
    ∃ cf : cvqcPrivate8_Config, Nonempty (cvqcPrivate8_Run (cvqcPrivate8_live .take b a 0 o) cf (4 * a + 1)) ∧
      cf.l = none ∧ cf.stk .output = unary (o + a / b) := by
  induction a using Nat.strong_induction_on generalizing o with
  | h a ih =>
    by_cases hab : a < b
    · have hRest : 0 < b - a := by omega
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hRest.ne'
      have hPair : cvqcPrivate8_Run (cvqcPrivate8_live .take b a 0 o) (cvqcPrivate8_live .take (q + 1) 0 a o) a := by
        have hB : q + 1 + a = b := by omega
        simpa only [Nat.zero_add, hB] using cvqcPrivate8_takePairs (q + 1) 0 0 o a
      have hRun := thenRun hPair (cvqcPrivate8_takeEnded q a o)
      refine ⟨cvqcPrivate8_done q 0 a o, ⟨weaken hRun (by omega)⟩, rfl, ?_⟩
      simp [cvqcPrivate8_done, cvqcPrivate8_store, Nat.div_eq_of_lt hab]
    · have hba : b ≤ a := by omega
      have hSmaller : a - b < a := by omega
      obtain ⟨cf, ⟨hRun⟩, hHalt, hOut⟩ := ih (a - b) hSmaller (o + 1)
      have hStep : cvqcPrivate8_Run (cvqcPrivate8_live .take b a 0 o) (cvqcPrivate8_live .take b (a - b) 0 (o + 1)) (2 * b + 2) := by
        simpa only [Nat.sub_add_cancel hba] using cvqcPrivate8_oneGroupRun b (a - b) o
      refine ⟨cf, ⟨weaken (thenRun hStep hRun) (by omega)⟩, hHalt, ?_⟩
      rw [hOut, Nat.div_eq_sub_div hb hba]
      congr 1
      omega

private theorem cvqcPrivate8_fullRun (a b : ℕ) :
    ∃ cf : cvqcPrivate8_Config, Nonempty (cvqcPrivate8_Run (cvqcPrivate8_start a b) cf (5 * a + 3)) ∧
      cf.l = none ∧ cf.stk .output = unary (a / b) := by
  cases b with
  | zero =>
    refine ⟨cvqcPrivate8_done 0 a 0 0, ⟨weaken (thenRun (cvqcPrivate8_loadRun a 0) (cvqcPrivate8_guardZeroRun a)) (by omega)⟩, rfl, ?_⟩
    simp [cvqcPrivate8_done, cvqcPrivate8_store]
  | succ b =>
    obtain ⟨cf, ⟨he⟩, hHalt, hOut⟩ := cvqcPrivate8_divideRun (b + 1) (by omega) a 0
    have h := thenRun (thenRun (cvqcPrivate8_loadRun a (b + 1)) (cvqcPrivate8_guardRun b a)) he
    exact ⟨cf, ⟨weaken h (by omega)⟩, hHalt, by simpa only [zero_add] using hOut⟩

/-- Divide by a publicly supplied unary divisor. Each pair step consumes
one numerator symbol, and each restored symbol was consumed in that group. -/
theorem quotient_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ a b : ℕ, f (encNat a ++ unary b) = unary (a / b) := by
  let D := ℕ × ℕ
  let input (p : D) := encNat p.1 ++ unary p.2
  let output (p : D) := unary (p.1 / p.2)
  have hClock (p : D) :
      ∃ t ≤ ((input p).length + 5) ^ 2, ∃ cf : cvqcPrivate8_Config,
        (flip bind (TM2.step cvqcPrivate8_program))^[t + 1] (some (cvqcPrivate8_start p.1 p.2)) = some cf ∧
          cf.l = none ∧ cf.stk .output = output p := by
    obtain ⟨cf, ⟨h⟩, hHalt, hOut⟩ := cvqcPrivate8_fullRun p.1 p.2
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      have hEq : cvqcPrivate8_start p.1 p.2 = cf := Option.some.inj he
      rw [← hEq] at hHalt
      cases hHalt
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hLen : (input p).length = p.1 + 1 + p.2 := by simp [input, encNat, unary]; omega
    have hSteps := h.steps_le_m
    rw [ht] at hSteps
    refine ⟨t, ?_, cf, he, hHalt, hOut⟩
    rw [pow_two]
    exact (show t ≤ 5 * ((input p).length + 5) by omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate8_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate8_program .load
    5 2 none (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate8_Stack => ([] : Str)) .input (input p) =
          cvqcPrivate8_store (encNat p.1 ++ unary p.2) [] [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate8_start, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun a b => hs (a, b)⟩

theorem div {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : UnaryTupleArithmetic.HasProgram f)
    (hg : UnaryTupleArithmetic.HasProgram g) : UnaryTupleArithmetic.HasProgram (fun a => f a / g a) := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  obtain ⟨q, hq, hqSpec⟩ := hg
  obtain ⟨fdiv, hDiv, hDivSpec⟩ := quotient_polytime
  let frame := affineField 1 0
  have hFrame (a : ℕ) : frame (unary a) = encNat a := by
    unfold frame
    rw [affineField_spec, Nat.one_mul, Nat.add_zero]
  refine ⟨fun w => fdiv (frame (p w) ++ q w), hDiv.comp (((affineField_polytime _ _).comp hp).append hq), ?_⟩
  intro a
  change fdiv (frame (p (UnaryTupleArithmetic.input a)) ++ q (UnaryTupleArithmetic.input a)) = _
  rw [hpSpec, hqSpec, hFrame]
  exact hDivSpec _ _

end QSampVerif.UnaryVariableDivision

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DynamicWirePlacement


set_option autoImplicit false

namespace QSampVerif.DynamicWirePlacement

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

private def cvqcPrivate9_cut (bits : ℕ) : ℕ := 3 * (bits + 1) + 3

private def cvqcPrivate9_place (n i c j : ℕ) : ℕ :=
  if j < c then n + 1 + j else if j = c then i else if j = c + 1 then n else n + 1 + (j - 2)

/-- A numeric version of the existing real compiler's dynamic wire placement. -/
def wireIndex (n bits i j : ℕ) : ℕ := cvqcPrivate9_place n i (cvqcPrivate9_cut bits) j

theorem wireIndex_eq_placement {n : ℕ} (bits : ℕ) (i : Fin n) (j : Fin (width bits)) :
    wireIndex n bits i.val j.val = (placement bits i j).val := by
  change _ = if j.val < 3 * (bits + 1) + 3 then n + 1 + j.val else
    if j = data bits then i.val else if j = phase bits then n else n + 1 + (j.val - 2)
  simp only [wireIndex, cvqcPrivate9_place, cvqcPrivate9_cut, Fin.ext_iff, data_val, phase_val]
  rfl

private inductive cvqcPrivate9_Stack where
  | input | width | target | cutoff | wire | common | reversed | output
  deriving DecidableEq

private instance cvqcPrivate9_instFintypeStack : Fintype cvqcPrivate9_Stack where
  elems := {.input, .width, .target, .cutoff, .wire, .common, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate9_Mode where
  | below | data | phase | above
  deriving DecidableEq

private instance cvqcPrivate9_instFintypeMode : Fintype cvqcPrivate9_Mode where
  elems := {.below, .data, .phase, .above}
  complete k := by cases k <;> decide

private inductive cvqcPrivate9_Label where
  | readWidth | readBits | readTarget | scan
  | readWire (left : Fin 3) | pair (left : Fin 3) | choose (left : Fin 3)
  | restoreCut (left : Fin 3) (mode : cvqcPrivate9_Mode)
  | extraWire (left : Fin 3)
  | copyParam (left : Fin 3) (mode : cvqcPrivate9_Mode) | restoreParam (left : Fin 3) (mode : cvqcPrivate9_Mode)
  | wireDone (left : Fin 3) | clearWidth | clearTarget | clearCut | finish
  deriving DecidableEq, Fintype

private def cvqcPrivate9_parameter : cvqcPrivate9_Mode → cvqcPrivate9_Stack
  | .data => .target
  | _ => .width

private def cvqcPrivate9_extraOne : cvqcPrivate9_Mode → Bool
  | .below | .above => true
  | _ => false

private def cvqcPrivate9_cutWrites (m : cvqcPrivate9_Mode) : List (cvqcPrivate9_Stack × Bool) :=
  (.cutoff, true) :: if cvqcPrivate9_extraOne m then [(.reversed, true)] else []

private def cvqcPrivate9_paramWrites : List (cvqcPrivate9_Stack × Bool) := [(.common, true), (.reversed, true)]

private def cvqcPrivate9_wireTerminator (m : cvqcPrivate9_Mode) : List (cvqcPrivate9_Stack × Bool) :=
  (if cvqcPrivate9_extraOne m then [(.reversed, true)] else []) ++ [(.reversed, false)]

private def cvqcPrivate9_afterCut (left : Fin 3) (m : cvqcPrivate9_Mode) : cvqcPrivate9_Label :=
  if m = .above then .extraWire left else .copyParam left m

private def cvqcPrivate9_afterWire (left : Fin 3) : cvqcPrivate9_Label :=
  if left.val = 0 then .scan else .readWire ⟨left.val - 1, by have := left.isLt; omega⟩

private def cvqcPrivate9_program : cvqcPrivate9_Label → Stmt cvqcPrivate9_Stack cvqcPrivate9_Label
  | .readWidth => scanUnary .input [(.width, true)] .readWidth (jump .readBits)
  | .readBits => scanUnary .input (List.replicate 3 (.cutoff, true)) .readBits
      (write (List.replicate 6 (.cutoff, true)) (jump .readTarget))
  | .readTarget => scanUnary .input [(.target, true)] .readTarget (jump .scan)
  | .scan => onPop .input (fun b => write [(.reversed, b)] (jump (.readWire (if b then 2 else 0))))
      (jump .clearWidth)
  | .readWire left => scanUnary .input [(.wire, true)] (.readWire left) (jump (.pair left))
  | .pair left => onPop .wire
      (fun _ => onPop .cutoff (fun _ => write [(.common, true)] (jump (.pair left)))
        (write [(.wire, true)] (jump (.choose left)))) (jump (.choose left))
  | .choose left => onPop .cutoff
      (fun _ => write [(.cutoff, true)] (jump (.restoreCut left .below)))
      (onPop .wire (fun _ => onPop .wire (fun _ => jump (.restoreCut left .above))
          (jump (.restoreCut left .phase))) (jump (.restoreCut left .data)))
  | .restoreCut left m => sweep .common (fun _ => cvqcPrivate9_cutWrites m) (.restoreCut left m) (jump (cvqcPrivate9_afterCut left m))
  | .extraWire left => sweep .wire (fun _ => [(.reversed, true)]) (.extraWire left) (jump (.copyParam left .above))
  | .copyParam left m => sweep (cvqcPrivate9_parameter m) (fun _ => cvqcPrivate9_paramWrites) (.copyParam left m)
      (write (cvqcPrivate9_wireTerminator m) (jump (.restoreParam left m)))
  | .restoreParam left m => sweep .common (fun b => [(cvqcPrivate9_parameter m, b)]) (.restoreParam left m)
      (jump (.wireDone left))
  | .wireDone left => jump (cvqcPrivate9_afterWire left)
  | .clearWidth => sweep .width (fun _ => []) .clearWidth (jump .clearTarget)
  | .clearTarget => sweep .target (fun _ => []) .clearTarget (jump .clearCut)
  | .clearCut => sweep .cutoff (fun _ => []) .clearCut (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate9_Config := Cfg cvqcPrivate9_Stack cvqcPrivate9_Label
private abbrev cvqcPrivate9_Run (a b : cvqcPrivate9_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate9_program) a (some b) t

private structure cvqcPrivate9_Registers where
  inp : Str
  width : ℕ
  target : ℕ
  cutoff : ℕ
  wire : ℕ
  common : ℕ
  rev : Str
  out : Str := []

private def cvqcPrivate9_Registers.cvqcPrivate9_store (r : cvqcPrivate9_Registers) : Stacks cvqcPrivate9_Stack
  | .input => r.inp
  | .width => unary r.width
  | .target => unary r.target
  | .cutoff => unary r.cutoff
  | .wire => unary r.wire
  | .common => unary r.common
  | .reversed => r.rev
  | .output => r.out

private theorem cvqcPrivate9_wire_update (R : cvqcPrivate9_Registers) (w : ℕ) :
    Function.update R.cvqcPrivate9_store .wire (unary w) = {R with wire := w}.cvqcPrivate9_store := by
  funext k
  cases k <;> rfl

private theorem cvqcPrivate9_cutoff_update (R : cvqcPrivate9_Registers) (w : ℕ) :
    Function.update R.cvqcPrivate9_store .cutoff (unary w) = {R with cutoff := w}.cvqcPrivate9_store := by
  funext k
  cases k <;> rfl

private theorem cvqcPrivate9_unary_length (n : ℕ) : (unary n).length = n := by simp [unary]
private theorem cvqcPrivate9_unary_reverse (n : ℕ) : (unary n).reverse = unary n := by simp [unary]

private theorem cvqcPrivate9_unary_append (m n : ℕ) : unary (m + n) = unary m ++ unary n :=
  List.replicate_add m n true

private def cvqcPrivate9_pairStep (left : Fin 3) (R : cvqcPrivate9_Registers) (j c : ℕ) :
    cvqcPrivate9_Run (cfg (.pair left) {R with wire := j + 1, cutoff := c + 1}.cvqcPrivate9_store)
      (cfg (.pair left) {R with wire := j, cutoff := c, common := R.common + 1}.cvqcPrivate9_store) 1 := by
  apply oneStep
  let S := {R with wire := j + 1, cutoff := c + 1}
  change some (stepAux (cvqcPrivate9_program (.pair left)) none S.cvqcPrivate9_store) = _
  rw [cvqcPrivate9_program, stepAux_onPop]
  change some (stepAux (onPop cvqcPrivate9_Stack.cutoff (fun _ => write [(.common, true)] (jump (cvqcPrivate9_Label.pair left)))
    (write [(.wire, true)] (jump (cvqcPrivate9_Label.choose left)))) (some true)
    (Function.update S.cvqcPrivate9_store .wire (unary j))) = _
  rw [cvqcPrivate9_wire_update, stepAux_onPop]
  change some (stepAux (write [(.common, true)] (jump (cvqcPrivate9_Label.pair left))) (some true)
    (Function.update {S with wire := j}.cvqcPrivate9_store .cutoff (unary c))) = _
  rw [cvqcPrivate9_cutoff_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate9_pairLeftEmpty (left : Fin 3) (R : cvqcPrivate9_Registers) (c : ℕ) :
    cvqcPrivate9_Run (cfg (.pair left) {R with wire := 0, cutoff := c}.cvqcPrivate9_store)
      (cfg (.choose left) {R with wire := 0, cutoff := c}.cvqcPrivate9_store) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate9_program (.pair left)) none _) = _
  rw [cvqcPrivate9_program, stepAux_onPop]
  rfl

private def cvqcPrivate9_pairRightEmpty (left : Fin 3) (R : cvqcPrivate9_Registers) (j : ℕ) :
    cvqcPrivate9_Run (cfg (.pair left) {R with wire := j + 1, cutoff := 0}.cvqcPrivate9_store)
      (cfg (.choose left) {R with wire := j + 1, cutoff := 0}.cvqcPrivate9_store) 1 := by
  apply oneStep
  let S := {R with wire := j + 1, cutoff := 0}
  change some (stepAux (cvqcPrivate9_program (.pair left)) none S.cvqcPrivate9_store) = _
  rw [cvqcPrivate9_program, stepAux_onPop]
  change some (stepAux (onPop cvqcPrivate9_Stack.cutoff (fun _ => write [(.common, true)] (jump (cvqcPrivate9_Label.pair left)))
    (write [(.wire, true)] (jump (cvqcPrivate9_Label.choose left)))) (some true)
    (Function.update S.cvqcPrivate9_store .wire (unary j))) = _
  rw [cvqcPrivate9_wire_update, stepAux_onPop]
  change some (stepAux (write [(.wire, true)] (jump (cvqcPrivate9_Label.choose left))) none {S with wire := j}.cvqcPrivate9_store) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate9_pairRun (left : Fin 3) (R : cvqcPrivate9_Registers) (j c : ℕ) :
    cvqcPrivate9_Run (cfg (.pair left) {R with wire := j, cutoff := c}.cvqcPrivate9_store)
      (cfg (.choose left) {R with wire := j - c, cutoff := c - j, common := R.common + min j c}.cvqcPrivate9_store)
      (min j c + 1) := by
  induction j generalizing R c with
  | zero => simpa using cvqcPrivate9_pairLeftEmpty left R c
  | succ j ih =>
    cases c with
    | zero => simpa using cvqcPrivate9_pairRightEmpty left R j
    | succ c =>
      have h := thenRun (cvqcPrivate9_pairStep left R j c) (ih {R with common := R.common + 1} c)
      rw [Nat.succ_min_succ]
      simp only [Nat.succ_sub_succ_eq_sub]
      simpa [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using h

private def cvqcPrivate9_chooseBelowRun (left : Fin 3) (R : cvqcPrivate9_Registers) (c : ℕ) :
    cvqcPrivate9_Run (cfg (.choose left) {R with cutoff := c + 1}.cvqcPrivate9_store)
      (cfg (.restoreCut left .below) {R with cutoff := c + 1}.cvqcPrivate9_store) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate9_program (.choose left)) none _) = _
  rw [cvqcPrivate9_program, stepAux_onPop]
  change some (stepAux (write [(.cutoff, true)] (jump (cvqcPrivate9_Label.restoreCut left .below))) (some true)
    (Function.update {R with cutoff := c + 1}.cvqcPrivate9_store .cutoff (unary c))) = _
  rw [cvqcPrivate9_cutoff_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate9_chooseEmptyMode : ℕ → cvqcPrivate9_Mode
  | 0 => .data
  | 1 => .phase
  | _ => .above

private def cvqcPrivate9_chooseEmptyRun (left : Fin 3) (R : cvqcPrivate9_Registers) (j : ℕ) :
    cvqcPrivate9_Run (cfg (.choose left) {R with cutoff := 0, wire := j}.cvqcPrivate9_store)
      (cfg (.restoreCut left (cvqcPrivate9_chooseEmptyMode j)) {R with cutoff := 0, wire := j - 2}.cvqcPrivate9_store) 1 := by
  let S := {R with cutoff := 0, wire := j}
  apply oneStep
  change some (stepAux (cvqcPrivate9_program (.choose left)) none S.cvqcPrivate9_store) = _
  rw [cvqcPrivate9_program, stepAux_onPop]
  change some (stepAux (onPop cvqcPrivate9_Stack.wire (fun _ => onPop cvqcPrivate9_Stack.wire
    (fun _ => jump (cvqcPrivate9_Label.restoreCut left .above)) (jump (cvqcPrivate9_Label.restoreCut left .phase)))
      (jump (cvqcPrivate9_Label.restoreCut left .data))) none S.cvqcPrivate9_store) = _
  rw [stepAux_onPop]
  cases j with
  | zero => rfl
  | succ j =>
    change some (stepAux (onPop cvqcPrivate9_Stack.wire (fun _ => jump (cvqcPrivate9_Label.restoreCut left .above))
      (jump (cvqcPrivate9_Label.restoreCut left .phase))) (some true) (Function.update S.cvqcPrivate9_store .wire (unary j))) = _
    rw [cvqcPrivate9_wire_update, stepAux_onPop]
    cases j with
    | zero => rfl
    | succ j =>
      change some (stepAux (jump (cvqcPrivate9_Label.restoreCut left .above)) (some true)
        (Function.update {S with wire := j + 1}.cvqcPrivate9_store .wire (unary j))) = _
      rw [cvqcPrivate9_wire_update, stepAux_jump]
      rfl

private def cvqcPrivate9_restoreCutResult (R : cvqcPrivate9_Registers) (m : cvqcPrivate9_Mode) : cvqcPrivate9_Registers :=
  { R with
    cutoff := R.common + R.cutoff
    common := 0
    rev := (if cvqcPrivate9_extraOne m then unary R.common else []) ++ R.rev }

private def cvqcPrivate9_restoreCutRun (left : Fin 3) (m : cvqcPrivate9_Mode) (R : cvqcPrivate9_Registers) :
    cvqcPrivate9_Run (cfg (.restoreCut left m) R.cvqcPrivate9_store) (cfg (cvqcPrivate9_afterCut left m) (cvqcPrivate9_restoreCutResult R m).cvqcPrivate9_store)
      (R.common + 1) := by
  have h := sweepExecution cvqcPrivate9_program cvqcPrivate9_Stack.common (fun _ => cvqcPrivate9_cutWrites m) (.restoreCut left m)
    (jump (cvqcPrivate9_afterCut left m)) rfl (by cases m <;> decide) R.cvqcPrivate9_store
  have hWords : ((R.cvqcPrivate9_store .common).flatMap fun _ => cvqcPrivate9_cutWrites m) =
      (List.replicate R.common (cvqcPrivate9_cutWrites m)).flatten := by
    simp [cvqcPrivate9_Registers.cvqcPrivate9_store, unary, List.flatMap_replicate]
  rw [hWords, stepAux_jump] at h
  have hStore : deposit (List.replicate R.common (cvqcPrivate9_cutWrites m)).flatten
      (Function.update R.cvqcPrivate9_store .common []) = (cvqcPrivate9_restoreCutResult R m).cvqcPrivate9_store := by
    funext k
    rw [deposit_replicate_apply]
    cases m <;> cases k <;> simp [cvqcPrivate9_restoreCutResult, cvqcPrivate9_Registers.cvqcPrivate9_store, cvqcPrivate9_cutWrites, cvqcPrivate9_extraOne, unary]
  rw [hStore] at h
  simpa [cvqcPrivate9_Registers.cvqcPrivate9_store, cvqcPrivate9_unary_length] using h

private def cvqcPrivate9_dumpExtraRun (left : Fin 3) (R : cvqcPrivate9_Registers) :
    cvqcPrivate9_Run (cfg (.extraWire left) R.cvqcPrivate9_store)
      (cfg (.copyParam left .above) {R with wire := 0, rev := unary R.wire ++ R.rev}.cvqcPrivate9_store)
      (R.wire + 1) := by
  have h := sweepExecution cvqcPrivate9_program cvqcPrivate9_Stack.wire (fun _ => [(cvqcPrivate9_Stack.reversed, true)]) (.extraWire left)
    (jump (.copyParam left .above)) rfl (by decide) R.cvqcPrivate9_store
  have hWords : ((R.cvqcPrivate9_store .wire).flatMap fun _ => [(cvqcPrivate9_Stack.reversed, true)]) =
      (List.replicate R.wire [(cvqcPrivate9_Stack.reversed, true)]).flatten := by
    simp [cvqcPrivate9_Registers.cvqcPrivate9_store, unary, List.flatMap_replicate]
  rw [hWords, stepAux_jump] at h
  have hStore : deposit (List.replicate R.wire [(cvqcPrivate9_Stack.reversed, true)]).flatten
      (Function.update R.cvqcPrivate9_store .wire []) = {R with wire := 0, rev := unary R.wire ++ R.rev}.cvqcPrivate9_store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [cvqcPrivate9_Registers.cvqcPrivate9_store, unary]
  rw [hStore] at h
  simpa [cvqcPrivate9_Registers.cvqcPrivate9_store, cvqcPrivate9_unary_length] using h

private def cvqcPrivate9_paramValue (R : cvqcPrivate9_Registers) : cvqcPrivate9_Mode → ℕ
  | .data => R.target
  | _ => R.width

private def cvqcPrivate9_setParam (R : cvqcPrivate9_Registers) (m : cvqcPrivate9_Mode) (value : ℕ) : cvqcPrivate9_Registers :=
  match m with
  | .data => {R with target := value}
  | _ => {R with width := value}

private theorem cvqcPrivate9_encNat_reverse (n : ℕ) : (encNat n).reverse = false :: unary n := by
  simp [encNat, unary, List.reverse_append]

private def cvqcPrivate9_copyParamRun (left : Fin 3) (m : cvqcPrivate9_Mode) (R : cvqcPrivate9_Registers) (hZero : R.common = 0) :
    let p := cvqcPrivate9_paramValue R m
    cvqcPrivate9_Run (cfg (.copyParam left m) R.cvqcPrivate9_store)
      (cfg (.wireDone left) {R with rev := (encNat (p + (cvqcPrivate9_extraOne m).toNat)).reverse ++ R.rev}.cvqcPrivate9_store)
      (2 * (p + 1)) := by
  let p := cvqcPrivate9_paramValue R m
  let R₁ := {cvqcPrivate9_setParam R m 0 with common := p, rev := unary p ++ R.rev}
  let r := (encNat (p + (cvqcPrivate9_extraOne m).toNat)).reverse ++ R.rev
  let R₂ := {R₁ with rev := r}
  have h := sweepExecution cvqcPrivate9_program (cvqcPrivate9_parameter m) (fun _ => cvqcPrivate9_paramWrites) (.copyParam left m)
    (write (cvqcPrivate9_wireTerminator m) (jump (.restoreParam left m))) rfl (by cases m <;> decide) R.cvqcPrivate9_store
  have hValue : R.cvqcPrivate9_store (cvqcPrivate9_parameter m) = unary p := by cases m <;> rfl
  have hWords : ((R.cvqcPrivate9_store (cvqcPrivate9_parameter m)).flatMap fun _ => cvqcPrivate9_paramWrites) =
      (List.replicate p cvqcPrivate9_paramWrites).flatten := by simp [hValue, unary, List.flatMap_replicate]
  rw [hWords, hValue, cvqcPrivate9_unary_length, stepAux_write, stepAux_jump] at h
  have hStore : deposit (List.replicate p cvqcPrivate9_paramWrites).flatten
      (Function.update R.cvqcPrivate9_store (cvqcPrivate9_parameter m) []) = R₁.cvqcPrivate9_store := by
    funext k
    rw [deposit_replicate_apply]
    cases m <;> cases k <;> simp [R₁, p, cvqcPrivate9_setParam, cvqcPrivate9_paramValue, cvqcPrivate9_Registers.cvqcPrivate9_store, cvqcPrivate9_paramWrites,
      cvqcPrivate9_parameter, unary, hZero]
  rw [hStore] at h
  have hTerm : deposit (cvqcPrivate9_wireTerminator m) R₁.cvqcPrivate9_store = R₂.cvqcPrivate9_store := by
    have hRev : r = false :: ((if cvqcPrivate9_extraOne m then [true] else []) ++ (unary p ++ R.rev)) := by
      dsimp only [r]
      rw [Nat.add_comm p, cvqcPrivate9_encNat_reverse, cvqcPrivate9_unary_append]
      cases m <;> rfl
    funext k
    rw [deposit_apply]
    cases m <;> cases k <;> simp [R₁, R₂, cvqcPrivate9_Registers.cvqcPrivate9_store, cvqcPrivate9_wireTerminator, cvqcPrivate9_extraOne, hRev]
  rw [hTerm] at h
  have hRestore := transferExecution cvqcPrivate9_program cvqcPrivate9_Stack.common (cvqcPrivate9_parameter m) (.restoreParam left m)
    (jump (.wireDone left)) rfl (by cases m <;> decide) R₂.cvqcPrivate9_store
  rw [stepAux_jump] at hRestore
  have hOut : Function.update (Function.update R₂.cvqcPrivate9_store .common []) (cvqcPrivate9_parameter m)
      ((R₂.cvqcPrivate9_store .common).reverse ++ R₂.cvqcPrivate9_store (cvqcPrivate9_parameter m)) = {R with rev := r}.cvqcPrivate9_store := by
    funext k
    cases m <;> cases k <;> simp [R₂, R₁, p, cvqcPrivate9_setParam, cvqcPrivate9_paramValue, cvqcPrivate9_Registers.cvqcPrivate9_store, cvqcPrivate9_parameter,
      unary, hZero]
  rw [hOut] at hRestore
  simpa [R₂, R₁, cvqcPrivate9_Registers.cvqcPrivate9_store, cvqcPrivate9_unary_length, two_mul, p, r] using thenRun h hRestore

private theorem cvqcPrivate9_reverse_prefix (a b : ℕ) (rev : Str) :
    (encNat a).reverse ++ (unary b ++ rev) = (encNat (a + b)).reverse ++ rev := by
  simp only [cvqcPrivate9_encNat_reverse, cvqcPrivate9_unary_append, List.cons_append, List.append_assoc]

private def cvqcPrivate9_translateRun (left : Fin 3) (R : cvqcPrivate9_Registers) (j : ℕ) :
    cvqcPrivate9_Run (cfg (.pair left) {R with wire := j, common := 0}.cvqcPrivate9_store)
      (cfg (.wireDone left)
        { R with
          wire := 0
          common := 0
          rev := (encNat (cvqcPrivate9_place R.width R.target R.cutoff j)).reverse ++ R.rev }.cvqcPrivate9_store)
      (8 * (R.width + R.target + R.cutoff + j + 1)) := by
  have hPair := cvqcPrivate9_pairRun left {R with common := 0} j R.cutoff
  by_cases hBelow : j < R.cutoff
  · have hMin : min j R.cutoff = j := Nat.min_eq_left (Nat.le_of_lt hBelow)
    have hWire : j - R.cutoff = 0 := by omega
    let rem := R.cutoff - j - 1
    have hRem : R.cutoff - j = rem + 1 := by dsimp [rem]; omega
    rw [hMin, hWire, hRem, Nat.zero_add] at hPair
    have hChoose := cvqcPrivate9_chooseBelowRun left {R with wire := 0, common := j} rem
    let S := {R with wire := 0, common := j, cutoff := rem + 1}
    have hRestore := cvqcPrivate9_restoreCutRun left .below S
    have hCut : j + (rem + 1) = R.cutoff := by omega
    let T := {R with wire := 0, common := 0, rev := unary j ++ R.rev}
    have hRestore' : cvqcPrivate9_Run (cfg (.restoreCut left .below) S.cvqcPrivate9_store)
        (cfg (.copyParam left .below) T.cvqcPrivate9_store) (j + 1) := by
      simpa [S, T, cvqcPrivate9_restoreCutResult, cvqcPrivate9_afterCut, cvqcPrivate9_extraOne, hCut] using hRestore
    have h := thenRun (thenRun (thenRun hPair hChoose) hRestore')
      (cvqcPrivate9_copyParamRun left .below T rfl)
    simp only [T, cvqcPrivate9_paramValue, cvqcPrivate9_extraOne, Bool.toNat_true, cvqcPrivate9_reverse_prefix] at h
    rw [cvqcPrivate9_place, if_pos hBelow]
    exact weaken h (by omega)
  · have hMin : min j R.cutoff = R.cutoff := Nat.min_eq_right (by omega)
    have hCut : R.cutoff - j = 0 := by omega
    rw [hMin, hCut, Nat.zero_add] at hPair
    by_cases hData : j = R.cutoff
    · have hWire : j - R.cutoff = 0 := by omega
      rw [hWire] at hPair
      let S := {R with wire := 0, common := R.cutoff, cutoff := 0}
      let T := {R with wire := 0, common := 0}
      have hChoose := cvqcPrivate9_chooseEmptyRun left {R with common := R.cutoff} 0
      have hRestore := cvqcPrivate9_restoreCutRun left .data S
      have hRestore' : cvqcPrivate9_Run (cfg (.restoreCut left .data) S.cvqcPrivate9_store)
          (cfg (.copyParam left .data) T.cvqcPrivate9_store) (R.cutoff + 1) := by
        simpa [S, T, cvqcPrivate9_restoreCutResult, cvqcPrivate9_afterCut, cvqcPrivate9_extraOne] using hRestore
      have h := thenRun (thenRun (thenRun hPair hChoose) hRestore')
        (cvqcPrivate9_copyParamRun left .data T rfl)
      simp only [T, cvqcPrivate9_paramValue, cvqcPrivate9_extraOne, Bool.toNat_false, Nat.add_zero] at h
      rw [cvqcPrivate9_place, if_neg hBelow, if_pos hData]
      exact weaken h (by omega)
    · by_cases hPhase : j = R.cutoff + 1
      · have hWire : j - R.cutoff = 1 := by omega
        rw [hWire] at hPair
        let S := {R with wire := 0, common := R.cutoff, cutoff := 0}
        let T := {R with wire := 0, common := 0}
        have hChoose := cvqcPrivate9_chooseEmptyRun left {R with common := R.cutoff} 1
        have hRestore := cvqcPrivate9_restoreCutRun left .phase S
        have hRestore' : cvqcPrivate9_Run (cfg (.restoreCut left .phase) S.cvqcPrivate9_store)
            (cfg (.copyParam left .phase) T.cvqcPrivate9_store) (R.cutoff + 1) := by
          simpa [S, T, cvqcPrivate9_restoreCutResult, cvqcPrivate9_afterCut, cvqcPrivate9_extraOne] using hRestore
        have h := thenRun (thenRun (thenRun hPair hChoose) hRestore')
          (cvqcPrivate9_copyParamRun left .phase T rfl)
        simp only [T, cvqcPrivate9_paramValue, cvqcPrivate9_extraOne, Bool.toNat_false, Nat.add_zero] at h
        rw [cvqcPrivate9_place, if_neg hBelow, if_neg hData, if_pos hPhase]
        exact weaken h (by omega)
      · let rem := j - R.cutoff - 2
        have hWire : j - R.cutoff = rem + 2 := by dsimp [rem]; omega
        rw [hWire] at hPair
        let S := {R with wire := rem, common := R.cutoff, cutoff := 0}
        let T := {R with wire := rem, common := 0, rev := unary R.cutoff ++ R.rev}
        let U := {R with wire := 0, common := 0, rev := unary rem ++ (unary R.cutoff ++ R.rev)}
        have hChoose := cvqcPrivate9_chooseEmptyRun left {R with common := R.cutoff} (rem + 2)
        have hRestore := cvqcPrivate9_restoreCutRun left .above S
        have hRestore' : cvqcPrivate9_Run (cfg (.restoreCut left .above) S.cvqcPrivate9_store)
            (cfg (.extraWire left) T.cvqcPrivate9_store) (R.cutoff + 1) := by
          simpa only [S, T, cvqcPrivate9_restoreCutResult, cvqcPrivate9_afterCut, cvqcPrivate9_extraOne, ↓reduceIte, Nat.add_zero] using hRestore
        have h := thenRun (thenRun (thenRun (thenRun hPair hChoose) hRestore') (cvqcPrivate9_dumpExtraRun left T))
          (cvqcPrivate9_copyParamRun left .above U rfl)
        have hRem : R.width + 1 + rem + R.cutoff = R.width + 1 + (j - 2) := by dsimp [rem]; omega
        simp only [T, U, cvqcPrivate9_paramValue, cvqcPrivate9_extraOne, Bool.toNat_true, cvqcPrivate9_reverse_prefix, hRem] at h
        rw [cvqcPrivate9_place, if_neg hBelow, if_neg hData, if_neg hPhase]
        have hLt : rem ≤ j := by dsimp [rem]; omega
        exact weaken h (by omega)

private def cvqcPrivate9_readWireRun (left : Fin 3) (R : cvqcPrivate9_Registers) (j : ℕ) (hZero : R.wire = 0) :
    cvqcPrivate9_Run (cfg (.readWire left) {R with inp := encNat j ++ R.inp}.cvqcPrivate9_store)
      (cfg (.pair left) {R with wire := j}.cvqcPrivate9_store) (j + 1) := by
  let S := {R with inp := encNat j ++ R.inp}
  have h := scanUnaryExecution cvqcPrivate9_program cvqcPrivate9_Stack.input [(cvqcPrivate9_Stack.wire, true)] (.readWire left)
    (jump (.pair left)) rfl (by simp) S.cvqcPrivate9_store j R.inp (by simp [S, cvqcPrivate9_Registers.cvqcPrivate9_store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate j [(cvqcPrivate9_Stack.wire, true)]).flatten
      (Function.update S.cvqcPrivate9_store .input R.inp) = {R with wire := j}.cvqcPrivate9_store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, cvqcPrivate9_Registers.cvqcPrivate9_store, unary, hZero]
  rwa [hStore] at h

private def cvqcPrivate9_readWidthRun (R : cvqcPrivate9_Registers) (n : ℕ) (hZero : R.width = 0) :
    cvqcPrivate9_Run (cfg .readWidth {R with inp := encNat n ++ R.inp}.cvqcPrivate9_store)
      (cfg .readBits {R with width := n}.cvqcPrivate9_store) (n + 1) := by
  let S := {R with inp := encNat n ++ R.inp}
  have h := scanUnaryExecution cvqcPrivate9_program cvqcPrivate9_Stack.input [(cvqcPrivate9_Stack.width, true)] .readWidth
    (jump .readBits) rfl (by simp) S.cvqcPrivate9_store n R.inp (by simp [S, cvqcPrivate9_Registers.cvqcPrivate9_store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate n [(cvqcPrivate9_Stack.width, true)]).flatten
      (Function.update S.cvqcPrivate9_store .input R.inp) = {R with width := n}.cvqcPrivate9_store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, cvqcPrivate9_Registers.cvqcPrivate9_store, unary, hZero]
  rwa [hStore] at h

private def cvqcPrivate9_readTargetRun (R : cvqcPrivate9_Registers) (i : ℕ) (hZero : R.target = 0) :
    cvqcPrivate9_Run (cfg .readTarget {R with inp := encNat i ++ R.inp}.cvqcPrivate9_store)
      (cfg .scan {R with target := i}.cvqcPrivate9_store) (i + 1) := by
  let S := {R with inp := encNat i ++ R.inp}
  have h := scanUnaryExecution cvqcPrivate9_program cvqcPrivate9_Stack.input [(cvqcPrivate9_Stack.target, true)] .readTarget
    (jump .scan) rfl (by simp) S.cvqcPrivate9_store i R.inp (by simp [S, cvqcPrivate9_Registers.cvqcPrivate9_store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate i [(cvqcPrivate9_Stack.target, true)]).flatten
      (Function.update S.cvqcPrivate9_store .input R.inp) = {R with target := i}.cvqcPrivate9_store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, cvqcPrivate9_Registers.cvqcPrivate9_store, unary, hZero]
  rwa [hStore] at h

private theorem cvqcPrivate9_flatten_unary (k n : ℕ) : (List.replicate n (unary k)).flatten = unary (k * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm, cvqcPrivate9_unary_append]

private def cvqcPrivate9_readBitsRun (R : cvqcPrivate9_Registers) (bits : ℕ) (hZero : R.cutoff = 0) :
    cvqcPrivate9_Run (cfg .readBits {R with inp := encNat bits ++ R.inp}.cvqcPrivate9_store)
      (cfg .readTarget {R with cutoff := cvqcPrivate9_cut bits}.cvqcPrivate9_store) (bits + 1) := by
  let S := {R with inp := encNat bits ++ R.inp}
  let letters := List.replicate 3 (cvqcPrivate9_Stack.cutoff, true)
  let terminator := List.replicate 6 (cvqcPrivate9_Stack.cutoff, true)
  have h := scanUnaryExecution cvqcPrivate9_program cvqcPrivate9_Stack.input letters .readBits
    (write terminator (jump .readTarget)) rfl (by simp [letters]) S.cvqcPrivate9_store bits R.inp
    (by simp [S, cvqcPrivate9_Registers.cvqcPrivate9_store, encNat])
  rw [stepAux_write, stepAux_jump] at h
  have hStore : deposit (List.replicate bits letters).flatten
      (Function.update S.cvqcPrivate9_store .input R.inp) = {R with cutoff := 3 * bits}.cvqcPrivate9_store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, cvqcPrivate9_Registers.cvqcPrivate9_store, hZero, letters]
    exact cvqcPrivate9_flatten_unary 3 bits
  have hTerm : deposit terminator {R with cutoff := 3 * bits}.cvqcPrivate9_store =
      {R with cutoff := cvqcPrivate9_cut bits}.cvqcPrivate9_store := by
    funext k
    rw [deposit_apply]
    cases k <;> simp [terminator, cvqcPrivate9_Registers.cvqcPrivate9_store]
    change unary 6 ++ unary (3 * bits) = unary (cvqcPrivate9_cut bits)
    rw [← cvqcPrivate9_unary_append]
    congr 1
    unfold cvqcPrivate9_cut
    omega
  rwa [hStore, hTerm] at h

private def cvqcPrivate9_live (n bits i : ℕ) (inp rev : Str) : cvqcPrivate9_Registers :=
  ⟨inp, n, i, cvqcPrivate9_cut bits, 0, 0, rev, []⟩

private def cvqcPrivate9_fieldTime (cap : ℕ) : ℕ := 160 * (cap + 1)

private def cvqcPrivate9_runField {n bits cap : ℕ} (i : Fin n) (left : Fin 3) (j : Fin (width bits))
    (inp rev : Str) (hN : n ≤ cap) (hB : bits ≤ cap) :
    cvqcPrivate9_Run (cfg (.readWire left) (cvqcPrivate9_live n bits i.val (encNat j.val ++ inp) rev).cvqcPrivate9_store)
      (cfg (cvqcPrivate9_afterWire left) (cvqcPrivate9_live n bits i.val inp
        ((encNat (placement bits i j).val).reverse ++ rev)).cvqcPrivate9_store) (cvqcPrivate9_fieldTime cap) := by
  let R := cvqcPrivate9_live n bits i.val inp rev
  let T := cvqcPrivate9_live n bits i.val inp ((encNat (placement bits i j).val).reverse ++ rev)
  have hRead := cvqcPrivate9_readWireRun left R j.val rfl
  have hMap := cvqcPrivate9_translateRun left R j.val
  have hPlace : cvqcPrivate9_place R.width R.target R.cutoff j.val = (placement bits i j).val :=
    wireIndex_eq_placement bits i j
  rw [hPlace] at hMap
  have hJump : cvqcPrivate9_Run (cfg (.wireDone left) T.cvqcPrivate9_store) (cfg (cvqcPrivate9_afterWire left) T.cvqcPrivate9_store) 1 := by
    apply oneStep
    rfl
  have h := thenRun (thenRun hRead hMap) hJump
  apply weaken h
  have hI := i.isLt
  have hJ := j.isLt
  unfold cvqcPrivate9_fieldTime
  simp only [R, cvqcPrivate9_live]
  unfold cvqcPrivate9_cut width at *
  omega

private def cvqcPrivate9_tagRun (n bits i : ℕ) (tag : Bool) (inp rev : Str) :
    cvqcPrivate9_Run (cfg .scan (cvqcPrivate9_live n bits i (tag :: inp) rev).cvqcPrivate9_store)
      (cfg (.readWire (if tag then 2 else 0)) (cvqcPrivate9_live n bits i inp (tag :: rev)).cvqcPrivate9_store) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate9_program .scan) none _) = _
  rw [cvqcPrivate9_program, stepAux_onPop]
  change some (stepAux (write [(cvqcPrivate9_Stack.reversed, tag)] (jump (cvqcPrivate9_Label.readWire (if tag then 2 else 0))))
    (some tag) (Function.update (cvqcPrivate9_live n bits i (tag :: inp) rev).cvqcPrivate9_store .input inp)) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate9_gateTime (cap : ℕ) : ℕ := 500 * (cap + 1)

private def cvqcPrivate9_runGate {n bits cap : ℕ} (i : Fin n) (g : RealInstr (width bits))
    (inp rev : Str) (hN : n ≤ cap) (hB : bits ≤ cap) :
    cvqcPrivate9_Run (cfg .scan (cvqcPrivate9_live n bits i.val (PhysicalEmitter.encodeGate g ++ inp) rev).cvqcPrivate9_store)
      (cfg .scan (cvqcPrivate9_live n bits i.val inp
        ((PhysicalEmitter.encodeGate (g.embed (placement bits i))).reverse ++ rev)).cvqcPrivate9_store)
      (cvqcPrivate9_gateTime cap) := by
  have hAfter : cvqcPrivate9_afterWire (0 : Fin 3) = .scan := by decide
  cases g with
  | h j =>
    have hTag := cvqcPrivate9_tagRun n bits i.val false (encNat j.val ++ inp) rev
    have hField := cvqcPrivate9_runField i 0 j inp (false :: rev) hN hB
    have h := thenRun hTag hField
    have hb : 1 + cvqcPrivate9_fieldTime cap ≤ cvqcPrivate9_gateTime cap := by unfold cvqcPrivate9_fieldTime cvqcPrivate9_gateTime; omega
    simpa only [hAfter, PhysicalEmitter.encodeGate, RealInstr.embed, List.cons_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using weaken h hb
  | ccz j k l =>
    let a := (encNat (placement bits i j).val).reverse
    let b := (encNat (placement bits i k).val).reverse
    let c := (encNat (placement bits i l).val).reverse
    have hTag := cvqcPrivate9_tagRun n bits i.val true
      (encNat j.val ++ (encNat k.val ++ (encNat l.val ++ inp))) rev
    have hFirst := cvqcPrivate9_runField i 2 j (encNat k.val ++ (encNat l.val ++ inp)) (true :: rev) hN hB
    have hSecond := cvqcPrivate9_runField i 1 k (encNat l.val ++ inp) (a ++ true :: rev) hN hB
    have hLast := cvqcPrivate9_runField i 0 l inp (b ++ (a ++ true :: rev)) hN hB
    have h := thenRun (thenRun (thenRun hTag hFirst) hSecond) hLast
    have hb : 1 + cvqcPrivate9_fieldTime cap + cvqcPrivate9_fieldTime cap + cvqcPrivate9_fieldTime cap ≤ cvqcPrivate9_gateTime cap := by
      unfold cvqcPrivate9_fieldTime cvqcPrivate9_gateTime
      omega
    simpa only [hAfter, PhysicalEmitter.encodeGate, RealInstr.embed, a, b, c, List.cons_append,
      List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append,
      List.nil_append] using weaken h hb

private def cvqcPrivate9_runWord {n bits cap : ℕ} (i : Fin n) (word : List (RealInstr (width bits)))
    (rev : Str) (hN : n ≤ cap) (hB : bits ≤ cap) :
    cvqcPrivate9_Run (cfg .scan (cvqcPrivate9_live n bits i.val (PhysicalEmitter.encodeWord word) rev).cvqcPrivate9_store)
      (cfg .scan (cvqcPrivate9_live n bits i.val []
        ((PhysicalEmitter.encodeWord (word.map (RealInstr.embed (placement bits i)))).reverse ++ rev)).cvqcPrivate9_store)
      (word.length * cvqcPrivate9_gateTime cap) := by
  induction word generalizing rev with
  | nil =>
    simp only [PhysicalEmitter.encodeWord, List.flatMap_nil, List.map_nil, List.reverse_nil,
      List.nil_append, List.length_nil, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have hGate := cvqcPrivate9_runGate i g (PhysicalEmitter.encodeWord gs) rev hN hB
    have hRest := ih ((PhysicalEmitter.encodeGate (g.embed (placement bits i))).reverse ++ rev)
    have h := thenRun hGate hRest
    simp only [PhysicalEmitter.encodeWord, List.map_cons, List.flatMap_cons, List.reverse_append,
      List.append_assoc, List.length_cons, Nat.add_mul, Nat.one_mul]
    rwa [Nat.add_comm (gs.length * cvqcPrivate9_gateTime cap)]

private def cvqcPrivate9_blank (inp : Str) : cvqcPrivate9_Registers := ⟨inp, 0, 0, 0, 0, 0, [], []⟩

private def cvqcPrivate9_initial (inp : Str) : cvqcPrivate9_Config := cfg .readWidth (cvqcPrivate9_blank inp).cvqcPrivate9_store

private def cvqcPrivate9_final (output : Str) : cvqcPrivate9_Config := ⟨none, none, {(cvqcPrivate9_blank []) with out := output}.cvqcPrivate9_store⟩

/-- Serialize the original width, ticket precision, and target wire before the H/CCZ word. -/
def request (n bits i : ℕ) (inp : Str) : Str :=
  encNat n ++ (encNat bits ++ (encNat i ++ inp))

private def cvqcPrivate9_headerRun (n bits i : ℕ) (inp : Str) :
    cvqcPrivate9_Run (cvqcPrivate9_initial (request n bits i inp)) (cfg .scan (cvqcPrivate9_live n bits i inp []).cvqcPrivate9_store)
      (n + 1 + (bits + 1) + (i + 1)) := by
  let R := cvqcPrivate9_blank (encNat bits ++ (encNat i ++ inp))
  let S := {(cvqcPrivate9_blank (encNat i ++ inp)) with width := n}
  let T := {(cvqcPrivate9_blank inp) with width := n, cutoff := cvqcPrivate9_cut bits}
  exact thenRun (thenRun (cvqcPrivate9_readWidthRun R n rfl) (cvqcPrivate9_readBitsRun S bits rfl))
    (cvqcPrivate9_readTargetRun T i rfl)

private def cvqcPrivate9_finishRun (n bits i : ℕ) (rev : Str) :
    cvqcPrivate9_Run (cfg .scan (cvqcPrivate9_live n bits i [] rev).cvqcPrivate9_store) (cvqcPrivate9_final rev.reverse)
      (1 + (n + 1) + (i + 1) + (cvqcPrivate9_cut bits + 1) + (rev.length + 1)) := by
  let R := cvqcPrivate9_live n bits i [] rev
  let S := {R with width := 0}
  let T := {S with target := 0}
  let U := {T with cutoff := 0}
  have hStart : cvqcPrivate9_Run (cfg .scan R.cvqcPrivate9_store) (cfg .clearWidth R.cvqcPrivate9_store) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate9_program .scan) none _) = _
    rw [cvqcPrivate9_program, stepAux_onPop]
    rfl
  have hWidth := discardExecution cvqcPrivate9_program cvqcPrivate9_Stack.width .clearWidth (jump .clearTarget) rfl R.cvqcPrivate9_store
  have hTarget := discardExecution cvqcPrivate9_program cvqcPrivate9_Stack.target .clearTarget (jump .clearCut) rfl S.cvqcPrivate9_store
  have hCut := discardExecution cvqcPrivate9_program cvqcPrivate9_Stack.cutoff .clearCut (jump .finish) rfl T.cvqcPrivate9_store
  have hFinish := transferExecution cvqcPrivate9_program cvqcPrivate9_Stack.reversed .output .finish .halt rfl (by decide) U.cvqcPrivate9_store
  have hWidthStore : Function.update R.cvqcPrivate9_store .width [] = S.cvqcPrivate9_store := by funext k; cases k <;> rfl
  have hTargetStore : Function.update S.cvqcPrivate9_store .target [] = T.cvqcPrivate9_store := by funext k; cases k <;> rfl
  have hCutStore : Function.update T.cvqcPrivate9_store .cutoff [] = U.cvqcPrivate9_store := by funext k; cases k <;> rfl
  have hEnd : Function.update (Function.update U.cvqcPrivate9_store .reversed []) cvqcPrivate9_Stack.output
      ((U.cvqcPrivate9_store .reversed).reverse ++ U.cvqcPrivate9_store .output) =
      {(cvqcPrivate9_blank []) with out := rev.reverse}.cvqcPrivate9_store := by
    funext k
    cases k <;> simp [U, T, S, R, cvqcPrivate9_live, cvqcPrivate9_blank, cvqcPrivate9_Registers.cvqcPrivate9_store]
  rw [hWidthStore, stepAux_jump] at hWidth
  rw [hTargetStore, stepAux_jump] at hTarget
  rw [hCutStore, stepAux_jump] at hCut
  rw [hEnd] at hFinish
  simpa [R, S, T, U, cvqcPrivate9_live, cvqcPrivate9_final, cvqcPrivate9_Registers.cvqcPrivate9_store, cvqcPrivate9_unary_length] using
    thenRun (thenRun (thenRun (thenRun hStart hWidth) hTarget) hCut) hFinish

private theorem cvqcPrivate9_word_size {n : ℕ} (word : List (RealInstr n)) :
    word.length ≤ (PhysicalEmitter.encodeWord word).length := by
  induction word with
  | nil => simp
  | cons g gs ih =>
    have hPos : 1 ≤ (PhysicalEmitter.encodeGate g).length := by
      cases g <;> simp [PhysicalEmitter.encodeGate]
    change gs.length + 1 ≤ (PhysicalEmitter.encodeGate g ++ PhysicalEmitter.encodeWord gs).length
    rw [List.length_append]
    omega

private theorem cvqcPrivate9_output_size {n bits cap : ℕ} (word : List (RealInstr (ambientWidth n bits)))
    (hN : n ≤ cap) (hB : bits ≤ cap) :
    (PhysicalEmitter.encodeWord word).length ≤ word.length * (40 * (cap + 1)) := by
  have hWire (j : Fin (ambientWidth n bits)) : (encNat j.val).length ≤ 4 * cap + 9 := by
    have hj := j.isLt
    unfold ambientWidth at hj
    simp [encNat]
    omega
  have hGate (g : RealInstr (ambientWidth n bits)) :
      (PhysicalEmitter.encodeGate g).length ≤ 40 * (cap + 1) := by
    cases g with
    | h j =>
      have := hWire j
      simp [PhysicalEmitter.encodeGate]
      omega
    | ccz i j k =>
      have := hWire i
      have := hWire j
      have := hWire k
      simp [PhysicalEmitter.encodeGate]
      omega
  induction word with
  | nil => simp [PhysicalEmitter.encodeWord]
  | cons g gs ih =>
    have := hGate g
    simp only [PhysicalEmitter.encodeWord, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul] at *
    omega

private def cvqcPrivate9_compilerRun {n bits : ℕ} (i : Fin n) (word : List (RealInstr (width bits))) :
    let inp := request n bits i.val (PhysicalEmitter.encodeWord word)
    let out := PhysicalEmitter.encodeWord (word.map (RealInstr.embed (placement bits i)))
    cvqcPrivate9_Run (cvqcPrivate9_initial inp) (cvqcPrivate9_final out) (600 * (inp.length + 1) ^ 2) := by
  let inp := request n bits i.val (PhysicalEmitter.encodeWord word)
  let out := PhysicalEmitter.encodeWord (word.map (RealInstr.embed (placement bits i)))
  let cap := inp.length
  have hCap : cap = n + 1 + (bits + 1 + (i.val + 1 + (PhysicalEmitter.encodeWord word).length)) := by
    simp [cap, inp, request, encNat]
    omega
  have hN : n ≤ cap := by omega
  have hB : bits ≤ cap := by omega
  have hLen : word.length ≤ cap := by have := cvqcPrivate9_word_size word; omega
  have hHeader := cvqcPrivate9_headerRun n bits i.val (PhysicalEmitter.encodeWord word)
  have hWord := cvqcPrivate9_runWord i word [] hN hB
  rw [List.append_nil] at hWord
  have hRun := thenRun (thenRun hHeader hWord) (cvqcPrivate9_finishRun n bits i.val out.reverse)
  rw [List.reverse_reverse, List.length_reverse] at hRun
  have hOut := cvqcPrivate9_output_size (word.map (RealInstr.embed (placement bits i))) hN hB
  rw [List.length_map] at hOut
  have hTime := Nat.mul_le_mul_right (cvqcPrivate9_gateTime cap) hLen
  have hOut' := hOut.trans (Nat.mul_le_mul_right _ hLen)
  change cvqcPrivate9_Run (cvqcPrivate9_initial inp) (cvqcPrivate9_final out) (600 * (cap + 1) ^ 2)
  apply weaken hRun
  unfold cvqcPrivate9_gateTime at *
  unfold cvqcPrivate9_cut
  have hI := i.isLt
  nlinarith

/-- The finite-stack machine copies the dynamic width metadata and relocates each operand. -/
def machine : FinTM2 where
  K := cvqcPrivate9_Stack
  Γ _ := Bool
  k₀ := .input
  k₁ := .output
  Λ := cvqcPrivate9_Label
  main := .readWidth
  σ := Option Bool
  initialState := none
  m := cvqcPrivate9_program

private theorem cvqcPrivate9_clockRun {a b : cvqcPrivate9_Config} {cap : ℕ} (h : cvqcPrivate9_Run a b cap)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ cap, (flip bind (TM2.step cvqcPrivate9_program))^[t + 1] (some a) = some b := by
  have hPos : h.steps ≠ 0 := by
    intro ht
    have e := h.evals_in_steps
    rw [ht] at e
    have hab : a = b := Option.some.inj e
    simp [hab, hStop] at hStart
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  have e := h.evals_in_steps
  rw [ht] at e
  exact ⟨t, by have := h.steps_le_m; omega, e⟩

/-- A single polynomial-time program relocates words for all widths, precisions,
and target indices in the real compiler. -/
theorem relocateWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n bits : ℕ) (i : Fin n) (word : List (RealInstr (width bits))),
        f (request n bits i.val (PhysicalEmitter.encodeWord word)) =
          PhysicalEmitter.encodeWord (word.map (RealInstr.embed (placement bits i))) := by
  let I := (n : ℕ) × (bits : ℕ) × Fin n × List (RealInstr (width bits))
  let inp (p : I) := request p.1 p.2.1 p.2.2.1.val (PhysicalEmitter.encodeWord p.2.2.2)
  let out (p : I) := PhysicalEmitter.encodeWord (p.2.2.2.map (RealInstr.embed (placement p.2.1 p.2.2.1)))
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 600) ^ 3, ∃ cf : cvqcPrivate9_Config,
        (flip bind (TM2.step cvqcPrivate9_program))^[t + 1] (some (cvqcPrivate9_initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 600 * (L + 1) ^ 2 ≤ (L + 600) ^ 3 := by
      rw [pow_succ' (L + 600) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have h := cvqcPrivate9_compilerRun p.2.2.1 p.2.2.2
    obtain ⟨t, ht, hr⟩ := cvqcPrivate9_clockRun (weaken h hBound) rfl rfl
    exact ⟨t, ht, cvqcPrivate9_final (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate9_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate9_program .readWidth
    600 3 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate9_Stack => ([] : Str)) .input (inp p) = (cvqcPrivate9_blank (inp p)).cvqcPrivate9_store := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate9_initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n bits i word => hs ⟨n, bits, i, word⟩⟩

end QSampVerif.DynamicWirePlacement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TicketReflectionSerializer


set_option autoImplicit false

namespace QSampVerif.TicketReflectionSerializer

open QAlgorithms.Complexity RealCompilerLayout TicketWordAssembly

private def cvqcPrivate10_flagWires (bits step : ℕ) (hstep : step ≤ bits) : Fin 3 ↪ Fin (width bits) where
  toFun i := ⟨![bits + 1 + step, 3 * bits + 8, 3 * bits + 9] i, by
    fin_cases i <;> simp [width] <;> omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> simp at he ⊢ <;> omega

private def cvqcPrivate10_startFlag (bits : ℕ) : Fin (width bits) := reflectionFlags bits 0

private def cvqcPrivate10_lastFlag (bits : ℕ) : Fin (width bits) := reflectionFlags bits (Fin.last (zeroPattern bits).length)

private def cvqcPrivate10_xTemplate : List (RealInstr 3) := RealInstr.xWord 0 1 2
private def cvqcPrivate10_zTemplate : List (RealInstr 3) := RealInstr.zWord 0 1 2

private theorem cvqcPrivate10_xTemplate_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    cvqcPrivate10_xTemplate.map (RealInstr.embed wire) = RealInstr.xWord (wire 0) (wire 1) (wire 2) := rfl

private theorem cvqcPrivate10_zTemplate_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    cvqcPrivate10_zTemplate.map (RealInstr.embed wire) = RealInstr.zWord (wire 0) (wire 1) (wire 2) := rfl

private def cvqcPrivate10_flagHead (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.xWord (cvqcPrivate10_startFlag bits) (zero bits) (spare bits)

private def cvqcPrivate10_flagPhase (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.zWord (cvqcPrivate10_startFlag bits) (zero bits) (spare bits)

private def cvqcPrivate10_lastPhase (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.zWord (cvqcPrivate10_lastFlag bits) (zero bits) (spare bits)

private theorem cvqcPrivate10_flagWires_aux (bits step : ℕ) (hs : step ≤ bits) :
    cvqcPrivate10_flagWires bits step hs 1 = zero bits ∧ cvqcPrivate10_flagWires bits step hs 2 = spare bits := by
  constructor <;> apply Fin.ext <;> rfl

private theorem cvqcPrivate10_flagWires_zero (bits : ℕ) : cvqcPrivate10_flagWires bits 0 (Nat.zero_le bits) 0 = cvqcPrivate10_startFlag bits := rfl

private theorem cvqcPrivate10_flagWires_last (bits : ℕ) : cvqcPrivate10_flagWires bits bits le_rfl 0 = cvqcPrivate10_lastFlag bits := by
  apply Fin.ext
  change bits + 1 + bits = bits + 1 + (zeroPattern bits).length
  rw [zeroPattern_length]

private theorem cvqcPrivate10_flagTemplate_polytime (isLast : Bool) (word : List (RealInstr 3)) :
    WordComputable (fun bits => word.map (RealInstr.embed
      (cvqcPrivate10_flagWires bits (if isLast then bits else 0) (by cases isLast <;> simp)))) := by
  let multiplier : Fin 3 → ℕ := ![if isLast then 2 else 1, 3, 3]
  let shift : Fin 3 → ℕ := ![1, 8, 9]
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime (fun i => affineField (multiplier i) (shift i))
    (fun i => affineField_polytime _ _) word
  refine ⟨f, hf, fun bits _ => hs (unary bits) _ _ (fun i => ?_)⟩
  rw [affineField_spec]
  congr 1
  fin_cases i <;> cases isLast <;> simp [multiplier, shift, cvqcPrivate10_flagWires]
  omega

private theorem cvqcPrivate10_flagHead_polytime : WordComputable cvqcPrivate10_flagHead := by
  have h := cvqcPrivate10_flagTemplate_polytime false cvqcPrivate10_xTemplate
  have hSpec : (fun bits => cvqcPrivate10_xTemplate.map (RealInstr.embed (cvqcPrivate10_flagWires bits 0 (Nat.zero_le bits)))) = cvqcPrivate10_flagHead := by
    funext bits
    rw [cvqcPrivate10_xTemplate_map, cvqcPrivate10_flagWires_zero, (cvqcPrivate10_flagWires_aux _ _ _).1, (cvqcPrivate10_flagWires_aux _ _ _).2, cvqcPrivate10_flagHead]
  exact hSpec ▸ h

private theorem cvqcPrivate10_flagPhase_polytime : WordComputable cvqcPrivate10_flagPhase := by
  have h := cvqcPrivate10_flagTemplate_polytime false cvqcPrivate10_zTemplate
  have hSpec : (fun bits => cvqcPrivate10_zTemplate.map (RealInstr.embed (cvqcPrivate10_flagWires bits 0 (Nat.zero_le bits)))) = cvqcPrivate10_flagPhase := by
    funext bits
    rw [cvqcPrivate10_zTemplate_map, cvqcPrivate10_flagWires_zero, (cvqcPrivate10_flagWires_aux _ _ _).1, (cvqcPrivate10_flagWires_aux _ _ _).2, cvqcPrivate10_flagPhase]
  exact hSpec ▸ h

private theorem cvqcPrivate10_lastPhase_polytime : WordComputable cvqcPrivate10_lastPhase := by
  have h := cvqcPrivate10_flagTemplate_polytime true cvqcPrivate10_zTemplate
  have hSpec : (fun bits => cvqcPrivate10_zTemplate.map (RealInstr.embed (cvqcPrivate10_flagWires bits bits le_rfl))) = cvqcPrivate10_lastPhase := by
    funext bits
    rw [cvqcPrivate10_zTemplate_map, cvqcPrivate10_flagWires_last, (cvqcPrivate10_flagWires_aux _ _ _).1, (cvqcPrivate10_flagWires_aux _ _ _).2, cvqcPrivate10_lastPhase]
  exact hSpec ▸ h

private def cvqcPrivate10_rowIndices (bits j : ℕ) : Fin 5 → ℕ := ![j, bits + 1 + j, bits + 2 + j, 3 * bits + 8, 3 * bits + 9]

private def cvqcPrivate10_rowWires (bits : ℕ) (j : Fin bits) : Fin 5 ↪ Fin (width bits) where
  toFun k := ⟨cvqcPrivate10_rowIndices bits j.val k, by
    have hJ := j.isLt
    fin_cases k <;> simp [cvqcPrivate10_rowIndices, width] <;> omega⟩
  inj' := by
    intro x y h
    have he : cvqcPrivate10_rowIndices bits j.val x = cvqcPrivate10_rowIndices bits j.val y := congrArg Fin.val h
    have hJ := j.isLt
    fin_cases x <;> fin_cases y <;> simp [cvqcPrivate10_rowIndices] at he ⊢ <;> omega

private def cvqcPrivate10_rowTemplate : List (RealInstr 5) :=
  RealInstr.xWord 0 3 4 ++ RealInstr.ccxWord 1 0 2 ++ RealInstr.xWord 0 3 4

private def cvqcPrivate10_reflectionRow (bits : ℕ) (j : Fin bits) : List (RealInstr (width bits)) :=
  cvqcPrivate10_rowTemplate.map (RealInstr.embed (cvqcPrivate10_rowWires bits j))

private theorem cvqcPrivate10_reflectionRow_eq (bits : ℕ) (j : Fin bits) :
    cvqcPrivate10_reflectionRow bits j = RealInstr.xWord (tickets bits j) (zero bits) (spare bits) ++
      RealInstr.ccxWord (reflectionFlags bits ⟨j.val, by rw [zeroPattern_length]; exact Nat.lt_succ_of_lt j.isLt⟩)
        (tickets bits j) (reflectionFlags bits ⟨j.val + 1, by rw [zeroPattern_length]; exact Nat.succ_lt_succ j.isLt⟩) ++
      RealInstr.xWord (tickets bits j) (zero bits) (spare bits) := by
  have h₀ : cvqcPrivate10_rowWires bits j 0 = tickets bits j := rfl
  have h₁ : cvqcPrivate10_rowWires bits j 1 = reflectionFlags bits
      ⟨j.val, by rw [zeroPattern_length]; exact Nat.lt_succ_of_lt j.isLt⟩ := rfl
  have h₂ : cvqcPrivate10_rowWires bits j 2 = reflectionFlags bits
      ⟨j.val + 1, by rw [zeroPattern_length]; exact Nat.succ_lt_succ j.isLt⟩ := by
    apply Fin.ext
    change bits + 2 + j.val = bits + 1 + (j.val + 1)
    omega
  have h₃ : cvqcPrivate10_rowWires bits j 3 = zero bits := rfl
  have h₄ : cvqcPrivate10_rowWires bits j 4 = spare bits := rfl
  have hSpec : cvqcPrivate10_reflectionRow bits j = RealInstr.xWord (cvqcPrivate10_rowWires bits j 0) (cvqcPrivate10_rowWires bits j 3) (cvqcPrivate10_rowWires bits j 4) ++
    RealInstr.ccxWord (cvqcPrivate10_rowWires bits j 1) (cvqcPrivate10_rowWires bits j 0) (cvqcPrivate10_rowWires bits j 2) ++
    RealInstr.xWord (cvqcPrivate10_rowWires bits j 0) (cvqcPrivate10_rowWires bits j 3) (cvqcPrivate10_rowWires bits j 4) := rfl
  rw [hSpec, h₀, h₁, h₂, h₃, h₄]

private theorem cvqcPrivate10_reflectionRows_eq (bits : ℕ) :
    RealInstr.basisReflectionRows (zeroPattern bits) (reflectionFlags bits) (zero bits) (spare bits) =
      (List.finRange bits).map (cvqcPrivate10_reflectionRow bits) := by
  apply List.ext_getElem
  · simp [RealInstr.basisReflectionRows]
  · intro j hj hj'
    have hIdx : j < bits := by simpa using hj'
    have hPat : j < (zeroPattern bits).length := by simpa
    have hPair : (zeroPattern bits)[j] = (tickets bits ⟨j, hIdx⟩, false) := by
      simp [zeroPattern, List.getElem_map, List.getElem_finRange]
    simp only [RealInstr.basisReflectionRows, List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
    rw [show (zeroPattern bits).get ⟨j, hPat⟩ = (tickets bits ⟨j, hIdx⟩, false) from hPair]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cvqcPrivate10_reflectionRow_eq]
    rfl

private def cvqcPrivate10_scale (n : ℕ) := StringTransducers.rewriteBits [] [] (fun _ => unary n)

private theorem cvqcPrivate10_scale_spec (n k : ℕ) : cvqcPrivate10_scale n (unary k) = unary (n * k) := by
  have hCopies : ∀ w : Str, w.flatMap (fun _ => unary n) = unary (n * w.length) := by
    intro w
    induction w with
    | nil => simp [unary]
    | cons b w ih =>
      simp only [List.flatMap_cons, List.length_cons, ih, Nat.mul_succ]
      rw [Nat.add_comm (n * w.length)]
      exact (List.replicate_add n (n * w.length) true).symm
  unfold cvqcPrivate10_scale StringTransducers.rewriteBits
  rw [List.nil_append, List.append_nil, hCopies]
  simp [unary]

private theorem cvqcPrivate10_rowField_polytime :
    ∃ f : ℕ → ℕ → ℕ → Str → Str,
      (∀ a d c : ℕ, PolyTimeComputable (f a d c)) ∧
      ∀ a d c w j : ℕ, f a d c (TicketRows.rowInput w j) = encNat (a * w + d * j + c) := by
  obtain ⟨width, hWidth, hw⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨index, hIndex, hi⟩ := TupleFieldEmitter.extractField_polytime 1
  let f (a d c : ℕ) := affineField 1 c ∘ (fun w => cvqcPrivate10_scale a (width w) ++ cvqcPrivate10_scale d (index w))
  have hScale (k : ℕ) : PolyTimeComputable (cvqcPrivate10_scale k) := StringTransducers.rewriteBits_polytime ..
  refine ⟨f, fun a d c => (affineField_polytime 1 c).comp (((hScale a).comp hWidth).append ((hScale d).comp hIndex)),
    fun a d c w j => ?_⟩
  have hWidthSpec : width (TicketRows.rowInput w j) = unary w := by
    exact hw [] rfl _ _
  have hIndexSpec : index (TicketRows.rowInput w j) = unary j := by
    have hCode : TicketRows.rowInput w j = tup [unary w] ++ selfDelim (unary j) ++ [] := by
      simp [TicketRows.rowInput, tup]
    rw [hCode, hi [unary w] rfl]
  change affineField 1 c (cvqcPrivate10_scale a (width (TicketRows.rowInput w j)) ++ cvqcPrivate10_scale d (index (TicketRows.rowInput w j))) = _
  rw [hWidthSpec, hIndexSpec, cvqcPrivate10_scale_spec, cvqcPrivate10_scale_spec]
  rw [show unary (a * w) ++ unary (d * j) = unary (a * w + d * j) from (List.replicate_add ..).symm,
    affineField_spec, Nat.one_mul]

private theorem cvqcPrivate10_reflectionRow_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (bits : ℕ) (j : Fin bits), f (TicketRows.rowInput bits j.val) = PhysicalEmitter.encodeWord (cvqcPrivate10_reflectionRow bits j) := by
  obtain ⟨field, hField, hs⟩ := cvqcPrivate10_rowField_polytime
  let a : Fin 5 → ℕ := ![0, 1, 1, 3, 3]
  let d : Fin 5 → ℕ := ![1, 1, 1, 0, 0]
  let c : Fin 5 → ℕ := ![0, 1, 2, 8, 9]
  obtain ⟨f, hf, hfSpec⟩ := fixedWordFromWires_polytime (fun k => field (a k) (d k) (c k)) (fun _ => hField ..) cvqcPrivate10_rowTemplate
  refine ⟨f, hf, fun bits j => hfSpec _ _ (cvqcPrivate10_rowWires bits j) (fun k => ?_)⟩
  rw [hs]
  congr 1
  fin_cases k <;> simp [a, d, c, cvqcPrivate10_rowWires, cvqcPrivate10_rowIndices] <;> omega

private theorem cvqcPrivate10_reflectionRows_polytime : WordComputable (fun bits => ((List.finRange bits).map (cvqcPrivate10_reflectionRow bits)).flatten) := by
  obtain ⟨row, hRow, hs⟩ := cvqcPrivate10_reflectionRow_polytime
  obtain ⟨rows, hRows, ht⟩ := TicketRows.rowInputs_polytime
  obtain ⟨map, hMap, hm⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨map ∘ rows, hMap.comp hRows, fun bits _ => ?_⟩
  change map (rows (unary bits)) = _
  rw [ht, hm, TicketRows.rowInputs, ← TicketRows.finRange_values]
  simp only [PhysicalEmitter.encodeWord, List.flatMap, List.map_flatten, List.map_map]
  have hRowCode : row ∘ TicketRows.rowInput bits ∘ Fin.val =
      fun j : Fin bits => (List.map PhysicalEmitter.encodeGate (cvqcPrivate10_reflectionRow bits j)).flatten := funext (hs bits)
  rw [hRowCode, List.flatten_flatten, List.map_map]
  rfl

/-- Serialize the exact zero-ticket reflection on the dynamically sized workspace. -/
theorem reflectionCode_polytime : WordComputable reflectionWord := by
  let forward (bits : ℕ) := cvqcPrivate10_flagHead bits ++ ((List.finRange bits).map (cvqcPrivate10_reflectionRow bits)).flatten
  have hForward : WordComputable forward := WordComputable.append cvqcPrivate10_flagHead_polytime cvqcPrivate10_reflectionRows_polytime
  have he : reflectionWord = fun bits => forward bits ++ cvqcPrivate10_lastPhase bits ++ (forward bits).reverse := by
    funext bits
    rw [reflectionWord, RealInstr.basisReflectionWord_eq_rows, cvqcPrivate10_reflectionRows_eq]
    rfl
  rw [he]
  exact WordComputable.append (WordComputable.append hForward cvqcPrivate10_lastPhase_polytime) (WordComputable.reverse hForward)

/-- Serialize the exact empty-pattern reflection supplying the amplifier's global sign. -/
theorem minusCode_polytime : WordComputable minusWord := by
  have he : minusWord = fun bits => cvqcPrivate10_flagHead bits ++ cvqcPrivate10_flagPhase bits ++ (cvqcPrivate10_flagHead bits).reverse := by
    funext bits
    rfl
  rw [he]
  exact WordComputable.append (WordComputable.append cvqcPrivate10_flagHead_polytime cvqcPrivate10_flagPhase_polytime)
    (WordComputable.reverse cvqcPrivate10_flagHead_polytime)

/-- A single unary-input classical machine emits the complete amplified T approximation
at every precision used by the target circuit compiler. -/
theorem effectiveAmplifiedCode_polytime : WordComputable amplifiedTWord :=
  amplifiedCode_polytime TicketRows.prepareCode_polytime effectiveSelectCode_polytime reflectionCode_polytime minusCode_polytime

end QSampVerif.TicketReflectionSerializer

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UnaryCeilingPower


set_option autoImplicit false

namespace QSampVerif.UnaryCeilingPower

open QAlgorithms.Complexity StateTransition Turing Turing.TM2 Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive cvqcPrivate11_Stack
  | input | quotient | output | grown
  deriving DecidableEq

private instance cvqcPrivate11_instFintypeStack : Fintype cvqcPrivate11_Stack where
  elems := {.input,.quotient,.output,.grown}
  complete s := by cases s <;> decide

private inductive cvqcPrivate11_Label
  | start | check | divide | restore | multiply | restorePower
  deriving DecidableEq

private instance cvqcPrivate11_instFintypeLabel : Fintype cvqcPrivate11_Label where
  elems := {.start,.check,.divide,.restore,.multiply,.restorePower}
  complete l := by cases l <;> decide

private def cvqcPrivate11_program (base growth : ℕ) : cvqcPrivate11_Label → Stmt cvqcPrivate11_Stack cvqcPrivate11_Label
  | .start => onPop .input (fun _ => write [(.output,true)] (jump .check)) (write [(.output,true)] .halt)
  | .check => onPop .input (fun _ => write [(.input,true)] (jump .divide)) .halt
  | .divide => Steane.UnaryTM2.divide .input base [(.quotient,true)] .divide (jump .restore)
  | .restore => sweep .quotient (fun b => [(.input,b)]) .restore (jump .multiply)
  | .multiply => sweep .output (fun _ => List.replicate growth (.grown,true)) .multiply (jump .restorePower)
  | .restorePower => sweep .grown (fun b => [(.output,b)]) .restorePower (jump .check)

private abbrev cvqcPrivate11_Config := Cfg cvqcPrivate11_Stack cvqcPrivate11_Label
private abbrev cvqcPrivate11_Run (base growth : ℕ) (a b : cvqcPrivate11_Config) (t : ℕ) := EvalsToInTime (TM2.step (cvqcPrivate11_program base growth)) a (some b) t

private def cvqcPrivate11_store (inp quotient out grown : ℕ) : Stacks cvqcPrivate11_Stack
  | .input => unary inp
  | .quotient => unary quotient
  | .output => unary out
  | .grown => unary grown

private def cvqcPrivate11_live (label : cvqcPrivate11_Label) (inp out : ℕ) : cvqcPrivate11_Config := cfg label (cvqcPrivate11_store inp 0 out 0)

private def cvqcPrivate11_final (out : ℕ) : cvqcPrivate11_Config := ⟨none,none,cvqcPrivate11_store 0 0 out 0⟩

private def cvqcPrivate11_divideRun (base growth n out : ℕ) (hBase : 1 < base) :
    cvqcPrivate11_Run base growth (cvqcPrivate11_live .divide n out) (cvqcPrivate11_live .multiply (n/base) out) (2*(n/base+1)) := by
  let S := cvqcPrivate11_store n 0 out 0
  let T := cvqcPrivate11_store 0 (n/base) out 0
  have h := divideExecution (cvqcPrivate11_program base growth) cvqcPrivate11_Stack.input base [(cvqcPrivate11_Stack.quotient,true)] .divide (jump .restore)
    rfl (by omega) (by simp) S
  rw [show (S cvqcPrivate11_Stack.input).length = n by simp [S,cvqcPrivate11_store,unary],stepAux_jump] at h
  have hStore : deposit (List.replicate (n/base) [(cvqcPrivate11_Stack.quotient,true)]).flatten
      (Function.update S .input []) = T := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S,T,cvqcPrivate11_store,unary]
  rw [hStore] at h
  have hR := transferExecution (cvqcPrivate11_program base growth) cvqcPrivate11_Stack.quotient .input .restore (jump .multiply) rfl (by decide) T
  have hRestore : Function.update (Function.update T .quotient []) cvqcPrivate11_Stack.input
      ((T .quotient).reverse ++ T .input) = cvqcPrivate11_store (n/base) 0 out 0 := by
    funext k
    cases k <;> simp [T,cvqcPrivate11_store,unary]
  rw [hRestore,stepAux_jump] at hR
  simpa [S,T,cvqcPrivate11_live,cvqcPrivate11_store,unary,two_mul] using thenRun h hR

private def cvqcPrivate11_multiplyRun (base growth n out : ℕ) :
    cvqcPrivate11_Run base growth (cvqcPrivate11_live .multiply n out) (cvqcPrivate11_live .check n (growth*out)) ((out+1)+(growth*out+1)) := by
  let S := cvqcPrivate11_store n 0 out 0
  let T := cvqcPrivate11_store n 0 0 (growth*out)
  let payload := List.replicate growth (cvqcPrivate11_Stack.grown,true)
  have h := sweepExecution (cvqcPrivate11_program base growth) cvqcPrivate11_Stack.output (fun _ => payload) .multiply (jump .restorePower)
    rfl (by intro b x hx; have hx' : x = (cvqcPrivate11_Stack.grown,true) := List.eq_of_mem_replicate hx; rw [hx']; decide) S
  rw [show S cvqcPrivate11_Stack.output = List.replicate out true from rfl,List.flatMap_replicate,stepAux_jump] at h
  have hStore : deposit (List.replicate out payload).flatten (Function.update S .output []) = T := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S,T,cvqcPrivate11_store,unary,payload,List.flatten_replicate_replicate,Nat.mul_comm]
  rw [hStore] at h
  have hR := transferExecution (cvqcPrivate11_program base growth) cvqcPrivate11_Stack.grown .output .restorePower (jump .check) rfl (by decide) T
  have hRestore : Function.update (Function.update T .grown []) cvqcPrivate11_Stack.output
      ((T .grown).reverse ++ T .output) = cvqcPrivate11_store n 0 (growth*out) 0 := by
    funext k
    cases k <;> simp [T,cvqcPrivate11_store,unary]
  rw [hRestore,stepAux_jump] at hR
  simpa [S,T,cvqcPrivate11_live,cvqcPrivate11_store,unary] using thenRun h hR

private def cvqcPrivate11_checkPositiveRun (base growth n out : ℕ) :
    cvqcPrivate11_Run base growth (cvqcPrivate11_live .check (n+1) out) (cvqcPrivate11_live .divide (n+1) out) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate11_program base growth .check) none _) = _
  rw [cvqcPrivate11_program,stepAux_onPop]
  change some (stepAux (write [(cvqcPrivate11_Stack.input,true)] (jump cvqcPrivate11_Label.divide)) (some true)
    (Function.update (cvqcPrivate11_store (n+1) 0 out 0) .input (unary n))) = _
  rw [stepAux_write,stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private theorem cvqcPrivate11_clog_step (base n : ℕ) (hBase : 1 < base) (hn : 0 < n) :
    Nat.clog base (n+1) = Nat.clog base (n/base+1)+1 := by
  rw [Nat.clog_of_one_lt hBase (show 1 < n+1 by omega)]
  rw [show n+1+base-1 = n+base by omega,Nat.add_div_right n (by omega)]

private def cvqcPrivate11_budget (n answer : ℕ) : ℕ := (n+1)*(2*(n+1)+2*(answer+1)+4)

private def cvqcPrivate11_checkRun (base growth : ℕ) (hBase : 1 < base) (hGrowth : 1 ≤ growth) (n out : ℕ) :
    let answer := out*growth^(Nat.clog base (n+1))
    cvqcPrivate11_Run base growth (cvqcPrivate11_live .check n out) (cvqcPrivate11_final answer) (cvqcPrivate11_budget n answer) := by
  cases n with
  | zero =>
    have hStop : cvqcPrivate11_Run base growth (cvqcPrivate11_live .check 0 out) (cvqcPrivate11_final out) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate11_program base growth .check) none _) = _
      rw [cvqcPrivate11_program,stepAux_onPop]
      rfl
    have hOne : 1 ≤ cvqcPrivate11_budget 0 out := by simp [cvqcPrivate11_budget]
    simpa using weaken hStop hOne
  | succ n =>
    let q := (n+1)/base
    let answer := out*growth^(Nat.clog base (n+1+1))
    have hQ : q < n+1 := Nat.div_lt_self (by omega) hBase
    have hAnswer : answer = (growth*out)*growth^(Nat.clog base (q+1)) := by
      dsimp only [answer,q]
      rw [cvqcPrivate11_clog_step base (n+1) hBase (by omega),pow_succ]
      ac_rfl
    have hLarge : growth*out ≤ answer := by
      rw [hAnswer]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have hOld : out ≤ answer := (Nat.le_mul_of_pos_left _ (by omega : 0 < growth)).trans hLarge
    have hSmallBudget : cvqcPrivate11_budget q answer ≤ (n+1)*(2*(n+1+1)+2*(answer+1)+4) := by
      apply Nat.mul_le_mul <;> omega
    have hCost : 1+2*(q+1)+(out+1+(growth*out+1)) ≤ 2*(n+1+1)+2*(answer+1)+4 := by omega
    have hRun := thenRun (thenRun (thenRun (cvqcPrivate11_checkPositiveRun base growth n out)
      (cvqcPrivate11_divideRun base growth (n+1) out hBase)) (cvqcPrivate11_multiplyRun base growth q out)) (cvqcPrivate11_checkRun base growth hBase hGrowth q (growth*out))
    rw [← hAnswer] at hRun
    change cvqcPrivate11_Run base growth (cvqcPrivate11_live .check (n+1) out) (cvqcPrivate11_final answer) (cvqcPrivate11_budget (n+1) answer)
    apply weaken hRun
    have hTotal := Nat.add_le_add hCost hSmallBudget
    exact hTotal.trans_eq (by unfold cvqcPrivate11_budget; ring)
termination_by n
decreasing_by omega

private theorem cvqcPrivate11_ceilBasePower_bound (base n : ℕ) (hBase : 1 < base) :
    base^(Nat.clog base n) ≤ base*(n+1) := by
  by_cases hn : n ≤ 1
  · have hc : Nat.clog base n = 0 := Nat.clog_of_right_le_one hn base
    rw [hc,pow_zero]
    exact Nat.mul_pos (by omega) (by omega)
  · have hc : 0 < Nat.clog base n := Nat.clog_pos hBase (by omega)
    have hp : base^(Nat.clog base n-1) < n := Nat.pow_pred_clog_lt_self hBase (by omega)
    conv_lhs => rw [show Nat.clog base n = Nat.clog base n-1+1 by omega,pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)

private def cvqcPrivate11_fullRun (base growth n : ℕ) (hBase : 1 < base) (hGrowth : 1 ≤ growth) :
    cvqcPrivate11_Run base growth (cvqcPrivate11_live .start n 0) (cvqcPrivate11_final (growth^Nat.clog base n))
      (1+cvqcPrivate11_budget n (growth^Nat.clog base n)) := by
  cases n with
  | zero =>
    have h : cvqcPrivate11_Run base growth (cvqcPrivate11_live .start 0 0) (cvqcPrivate11_final 1) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate11_program base growth .start) none _) = _
      rw [cvqcPrivate11_program,stepAux_onPop]
      change some (stepAux (write [(cvqcPrivate11_Stack.output,true)] .halt) none (cvqcPrivate11_store 0 0 0 0)) = _
      rw [stepAux_write]
      have hStore : deposit [(cvqcPrivate11_Stack.output,true)] (cvqcPrivate11_store 0 0 0 0) = cvqcPrivate11_store 0 0 1 0 := by
        funext k
        cases k <;> rfl
      rw [hStore]
      rfl
    simpa only [Nat.clog_zero_right,pow_zero] using weaken h (show 1 ≤ 1+cvqcPrivate11_budget 0 1 by omega)
  | succ n =>
    have hStart : cvqcPrivate11_Run base growth (cvqcPrivate11_live .start (n+1) 0) (cvqcPrivate11_live .check n 1) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate11_program base growth .start) none _) = _
      rw [cvqcPrivate11_program,stepAux_onPop]
      change some (stepAux (write [(cvqcPrivate11_Stack.output,true)] (jump cvqcPrivate11_Label.check)) (some true)
        (Function.update (cvqcPrivate11_store (n+1) 0 0 0) .input (unary n))) = _
      rw [stepAux_write,stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    have h := thenRun hStart (cvqcPrivate11_checkRun base growth hBase hGrowth n 1)
    simp only [one_mul] at h
    apply weaken h
    apply Nat.add_le_add_left
    unfold cvqcPrivate11_budget
    apply Nat.mul_le_mul <;> omega

/-- Use repeated division to take a ceiling logarithm, while multiplying
by a fixed integer on a second unary stack. A fixed polynomial relation
between the two bases keeps the unary output and the clock polynomial. -/
theorem polytime (base growth degree : ℕ) (hBase : 1 < base) (hGrowth : 1 ≤ growth) (hDegree : growth ≤ base^degree) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n : ℕ, f (unary n) = unary (growth^Nat.clog base n) := by
  let offset := base+10
  let exponent := 2*(degree+3)
  let out (n : ℕ) := unary (growth^Nat.clog base n)
  have hClock (n : ℕ) : ∃ t ≤ ((unary n).length+offset)^exponent, ∃ cf : cvqcPrivate11_Config,
      (flip bind (TM2.step (cvqcPrivate11_program base growth)))^[t+1] (some (cvqcPrivate11_live .start n 0)) = some cf ∧
        cf.l = none ∧ cf.stk .output = out n := by
    let answer := growth^Nat.clog base n
    let factor := (base+10)*(n+1)
    have hf : 10 ≤ factor := Nat.le_mul_of_pos_right _ (by omega) |>.trans' (by omega)
    have hN : n+1 ≤ factor := Nat.le_mul_of_pos_left _ (by omega)
    have hAnswer : answer ≤ factor^degree := by
      calc
        _ ≤ (base^degree)^(Nat.clog base n) := Nat.pow_le_pow_left hDegree _
        _ = (base^Nat.clog base n)^degree := by rw [← pow_mul,← pow_mul,Nat.mul_comm degree]
        _ ≤ factor^degree := by
          apply Nat.pow_le_pow_left _ _
          exact (cvqcPrivate11_ceilBasePower_bound base n hBase).trans (Nat.mul_le_mul_right _ (by omega))
    have hPow : 1 ≤ factor^degree := Nat.one_le_pow _ _ (by omega)
    have hProd : factor ≤ factor*(factor^degree) := Nat.le_mul_of_pos_right _ (by omega)
    have hPow' : factor^degree ≤ factor*(factor^degree) := Nat.le_mul_of_pos_left _ (by omega)
    have hExtra : 1 ≤ factor*(factor^degree) := hPow.trans hPow'
    have hLinear : 2*(n+1)+2*(answer+1)+4+1 ≤ factor^(degree+2) := by
      calc
        _ ≤ 10*(factor*(factor^degree)) := by omega
        _ ≤ factor^(degree+2) := by
          rw [pow_add,pow_two]
          calc
            _ ≤ factor*(factor*(factor^degree)) := Nat.mul_le_mul_right _ hf
            _ = _ := by ac_rfl
    have hBudget : 1+cvqcPrivate11_budget n answer ≤ factor^(degree+3) := by
      calc
        _ ≤ cvqcPrivate11_budget n answer+(n+1) := by omega
        _ = (n+1)*(2*(n+1)+2*(answer+1)+4+1) := by unfold cvqcPrivate11_budget; ring
        _ ≤ factor*factor^(degree+2) := Nat.mul_le_mul hN hLinear
        _ = _ := (pow_succ' _ _).symm
    have hBound : 1+cvqcPrivate11_budget n answer ≤ ((unary n).length+offset)^exponent := by
      apply hBudget.trans
      rw [show (unary n).length = n by simp [unary],show exponent = 2*(degree+3) from rfl,pow_mul]
      apply Nat.pow_le_pow_left _ _
      rw [pow_two]
      exact Nat.mul_le_mul (by dsimp [offset]; omega) (by dsimp [offset]; omega)
    let h := weaken (cvqcPrivate11_fullRun base growth n hBase hGrowth) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime := h.steps_le_m
    exact ⟨t,by omega,cvqcPrivate11_final answer,he,rfl,rfl⟩
  obtain ⟨f,hf,hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate11_Stack) (Γ := fun _ => Bool) .input .output (cvqcPrivate11_program base growth) .start
    offset exponent none (Equiv.refl Bool) (Equiv.refl Bool) unary out (by
      intro n
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate11_Stack => ([] : Str)) .input (unary n) = cvqcPrivate11_store n 0 0 0 := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm,hId,List.map_id,cvqcPrivate11_live,cfg,hInit] using hClock n)
  exact ⟨f,hf,hs⟩

end QSampVerif.UnaryCeilingPower

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PhysicalGateTags


set_option autoImplicit false

namespace QSampVerif.PhysicalEmitter

open QAlgorithms.Complexity StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2

/-- An H gate consumes a different preparation supply than a CCZ gate. Its
public type tag is independent of the wire operands. -/
def gateTag {n : ℕ} : RealInstr n → Bool
  | .h _ => false
  | .ccz .. => true

private inductive cvqcPrivate12_Stack where
  | input | output
  deriving DecidableEq

private instance cvqcPrivate12_instFintypeStack : Fintype cvqcPrivate12_Stack where
  elems := {.input,.output}
  complete j := by cases j <;> decide

private inductive cvqcPrivate12_Label where
  | tag | field (remaining : Fin 3)
  deriving DecidableEq, Fintype

private def cvqcPrivate12_afterField (k : Fin 3) : cvqcPrivate12_Label :=
  if h : 0 < k.val then .field ⟨k.val - 1, by have := k.isLt; omega⟩ else .tag

private def cvqcPrivate12_program : cvqcPrivate12_Label → Stmt cvqcPrivate12_Stack cvqcPrivate12_Label
  | .tag => onPop .input (fun b => write [(.output,b)] (jump (.field (if b then 2 else 0)))) .halt
  | .field k => scanUnary .input [] (.field k) (jump (cvqcPrivate12_afterField k))

private abbrev cvqcPrivate12_Config := Cfg cvqcPrivate12_Stack cvqcPrivate12_Label
private abbrev cvqcPrivate12_Run (a b : cvqcPrivate12_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate12_program) a (some b) t

private def cvqcPrivate12_store (input output : Str) : Stacks cvqcPrivate12_Stack
  | .input => input
  | .output => output

private def cvqcPrivate12_live (l : cvqcPrivate12_Label) (input output : Str) : cvqcPrivate12_Config := cfg l (cvqcPrivate12_store input output)
private def cvqcPrivate12_done (output : Str) : cvqcPrivate12_Config := ⟨none,none,cvqcPrivate12_store [] output⟩

private def cvqcPrivate12_tagRun (b : Bool) (input out : Str) :
    cvqcPrivate12_Run (cvqcPrivate12_live .tag (b::input) out) (cvqcPrivate12_live (.field (if b then 2 else 0)) input (b::out)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate12_program .tag) none (cvqcPrivate12_store (b::input) out)) = _
  rw [cvqcPrivate12_program,stepAux_onPop]
  change some (stepAux (write [(cvqcPrivate12_Stack.output,b)] (jump (cvqcPrivate12_Label.field (if b then 2 else 0)))) (some b)
    (Function.update (cvqcPrivate12_store (b::input) out) .input input)) = _
  rw [stepAux_write,stepAux_jump]
  congr 2
  funext j
  cases j <;> rfl

private def cvqcPrivate12_fieldRun (k : Fin 3) (i : ℕ) (input out : Str) :
    cvqcPrivate12_Run (cvqcPrivate12_live (.field k) (encNat i ++ input) out) (cvqcPrivate12_live (cvqcPrivate12_afterField k) input out) (i+1) := by
  let s := cvqcPrivate12_store (encNat i ++ input) out
  have h := scanUnaryExecution cvqcPrivate12_program cvqcPrivate12_Stack.input [] (.field k) (jump (cvqcPrivate12_afterField k)) rfl (by simp)
    s i input (by simp [s,cvqcPrivate12_store,encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate i ([] : List (cvqcPrivate12_Stack × Bool))).flatten
      (Function.update s .input input) = cvqcPrivate12_store input out := by
    funext j
    rw [deposit_replicate_apply]
    cases j <;> simp [s,cvqcPrivate12_store]
  rw [hStore] at h
  exact h

private def cvqcPrivate12_gateRun {n : ℕ} (g : RealInstr n) (input out : Str) :
    cvqcPrivate12_Run (cvqcPrivate12_live .tag (encodeGate g ++ input) out) (cvqcPrivate12_live .tag input (gateTag g :: out)) (encodeGate g).length := by
  have h0 : cvqcPrivate12_afterField 0 = .tag := by decide
  have h1 : cvqcPrivate12_afterField 1 = .field 0 := by decide
  have h2 : cvqcPrivate12_afterField 2 = .field 1 := by decide
  cases g with
  | h i =>
    have hField := cvqcPrivate12_fieldRun 0 i.val input (false::out)
    rw [h0] at hField
    have h := thenRun (cvqcPrivate12_tagRun false (encNat i.val ++ input) out) hField
    simpa [encodeGate,gateTag,encNat,Nat.add_comm] using h
  | ccz i j k =>
    have hA := cvqcPrivate12_fieldRun 2 i.val (encNat j.val ++ (encNat k.val ++ input)) (true::out)
    have hB := cvqcPrivate12_fieldRun 1 j.val (encNat k.val ++ input) (true::out)
    have hC := cvqcPrivate12_fieldRun 0 k.val input (true::out)
    rw [h2] at hA
    rw [h1] at hB
    rw [h0] at hC
    have h := thenRun (thenRun (thenRun (cvqcPrivate12_tagRun true _ out) hA) hB) hC
    have hLen : 1+(i.val+1)+(j.val+1)+(k.val+1) = (encodeGate (.ccz i j k)).length := by
      simp [encodeGate,encNat]
      omega
    rw [hLen] at h
    simpa [encodeGate,gateTag,List.append_assoc] using h

private def cvqcPrivate12_wordRun {n : ℕ} (gs : List (RealInstr n)) (out : Str) :
    cvqcPrivate12_Run (cvqcPrivate12_live .tag (encodeWord gs) out) (cvqcPrivate12_live .tag [] ((gs.map gateTag).reverse ++ out))
      (encodeWord gs).length := by
  induction gs generalizing out with
  | nil => exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have h := thenRun (cvqcPrivate12_gateRun g (encodeWord gs) out) (ih (gateTag g::out))
    simpa only [encodeWord,List.flatMap_cons,List.length_append,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append] using h

private def cvqcPrivate12_tagsReverseRun {n : ℕ} (gs : List (RealInstr n)) :
    cvqcPrivate12_Run (cvqcPrivate12_live .tag (encodeWord gs) []) (cvqcPrivate12_done (gs.map gateTag).reverse) ((encodeWord gs).length+1) := by
  have hStop : cvqcPrivate12_Run (cvqcPrivate12_live .tag [] (gs.map gateTag).reverse) (cvqcPrivate12_done (gs.map gateTag).reverse) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate12_program .tag) none _) = _
    rw [cvqcPrivate12_program,stepAux_onPop]
    rfl
  have h := cvqcPrivate12_wordRun gs []
  rw [List.append_nil] at h
  exact thenRun h hStop

/-- Read precisely one type tag per complete gate, in the same order as
the public H/CCZ word. -/
theorem gateTags_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (gs : List (RealInstr n)),
      f (encodeWord gs) = gs.map gateTag := by
  let D := Σ n : ℕ, List (RealInstr n)
  let input : D → Str := fun p => encodeWord p.2
  let output : D → Str := fun p => (p.2.map gateTag).reverse
  have hClock (p : D) :
      ∃ t ≤ ((input p).length+1)^2, ∃ cf : cvqcPrivate12_Config,
        (flip bind (TM2.step cvqcPrivate12_program))^[t+1] (some (cvqcPrivate12_live .tag (input p) [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = output p := by
    let h := cvqcPrivate12_tagsReverseRun p.2
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hb := h.steps_le_m
    rw [ht] at hb
    exact ⟨t, (show t ≤ (input p).length+1 by exact Nat.le_of_succ_le hb).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _), cvqcPrivate12_done (output p), he, rfl, rfl⟩
  obtain ⟨parse,hParse,hp⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate12_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate12_program .tag
    1 2 none (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate12_Stack => ([] : Str)) .input (input p) = cvqcPrivate12_store (input p) [] := by
        funext j
        cases j <;> rfl
      simpa only [Equiv.refl_symm,hId,List.map_id,cvqcPrivate12_live,cfg,hInit] using hClock p)
  obtain ⟨reverse,hReverse,hr⟩ := GateWordReverse.reverseReal_polytime
  have hParser : PolyTimeComputable parse := hParse
  refine ⟨parse ∘ reverse,hParser.comp hReverse,?_⟩
  intro n gs
  change parse (reverse (encodeWord gs)) = _
  rw [hr,show parse (encodeWord gs.reverse) = (gs.reverse.map gateTag).reverse from hp ⟨n,gs.reverse⟩,
    List.map_reverse,List.reverse_reverse]

end QSampVerif.PhysicalEmitter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeJointReadoutFlag


set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket NativeControlledGates
open scoped Classical

attribute [local irreducible] NativeControlledGates.toffoli

/-- The output bit of the native test can combine the original verifier
acceptance and the separate quantum distinguisher output. -/
def jointReadoutFlag {n : ℕ} (a b : Fin n) (h : a ≠ b) : Layered (n+1) :=
  singletonLayers [toffoli (coreWire n 1 a) (coreWire n 1 b) (packetWire n 1 0)
    (fun e => h ((coreWire n 1).injective e))
    (fun e => by have he := congrArg Fin.val e; change a.val = n at he; omega)
    (fun e => by have he := congrArg Fin.val e; change b.val = n at he; omega)]

theorem jointReadoutFlag_size_le {n : ℕ} (a b : Fin n) (h : a ≠ b) : numInstr (jointReadoutFlag a b h) ≤ 37 := by
  rw [jointReadoutFlag,singletonLayers_numInstr]
  simp only [numInstr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,toffoli_length,Nat.le_refl]

theorem jointReadoutFlag_valid {n : ℕ} (a b : Fin n) (h : a ≠ b) : ∀ l ∈ jointReadoutFlag a b h, LayerOk l :=
  singletonLayers_layerOk _

/-- A one-wire read of the clean output flag exactly measures the joint
event on the prior arbitrary state. -/
theorem jointReadoutFlag_probability {n : ℕ} (a b : Fin n) (h : a ≠ b) (ψ : QState n) :
    (∑ x : Qubits (n+1), if x (packetWire n 1 0) then
      ‖runLayered (jointReadoutFlag a b h) (withPacket ψ (fun _ => false)) x‖^2 else 0) =
      ∑ x : Qubits n, if x a && x b then ‖ψ x‖^2 else 0 := by
  classical
  let A := coreWire n 1 a
  let B := coreWire n 1 b
  let t := packetWire n 1 0
  have hAB : A ≠ B := fun hx => h ((coreWire n 1).injective hx)
  have hA : A ≠ t := by intro e; have he := congrArg Fin.val e; change a.val = n at he; omega
  have hB : B ≠ t := by intro e; have he := congrArg Fin.val e; change b.val = n at he; omega
  let flip (x : Qubits (n+1)) := Function.update x t (xor (x t) (x A && x B))
  have hInv : Function.Involutive flip := by
    intro x
    funext j
    by_cases hj : j = t
    · subst j
      simp only [flip,Function.update_self,Function.update_of_ne hA,Function.update_of_ne hB]
      cases x t <;> cases x A <;> cases x B <;> rfl
    · simp only [flip,Function.update_of_ne hj]
  let e : Qubits (n+1) ≃ Qubits (n+1) := ⟨flip,flip,hInv,hInv⟩
  have hRun (x : Qubits (n+1)) : runLayered (jointReadoutFlag a b h) (withPacket ψ (fun _ => false)) x =
      withPacket ψ (fun _ => false) (flip x) := by
    let word := toffoli A B t hAB hA hB
    have hDef : jointReadoutFlag a b h = singletonLayers [word] := rfl
    have hFlat : runLayered (singletonLayers [word]) (withPacket ψ (fun _ => false)) =
        runLayer word (withPacket ψ (fun _ => false)) := singletonLayers_run [word] _
    rw [hDef,hFlat]
    exact run_toffoli A B t hAB hA hB (withPacket ψ (fun _ => false)) x
  calc
    _ = ∑ x : Qubits (n+1), if xor (x t) (x A && x B) then ‖withPacket ψ (fun _ => false) x‖^2 else 0 := by
      apply Fintype.sum_equiv e
      intro x
      rw [hRun]
      change (if x t then ‖withPacket ψ (fun _ => false) (flip x)‖^2 else 0) =
        (if xor ((flip x) t) ((flip x) A && (flip x) B) then ‖withPacket ψ (fun _ => false) (flip x)‖^2 else 0)
      have he : xor ((flip x) t) ((flip x) A && (flip x) B) = x t :=
        (Function.update_self t _ _).symm.trans (congrFun (hInv x) t)
      rw [he]
    _ = ∑ x : Qubits (n+1), if x A && x B then ‖withPacket ψ (fun _ => false) x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∘ packetWire n 1 = (fun _ => false)
      · have hZero : x t = false := congrFun hx 0
        simp only [hZero,Bool.false_xor]
      · simp only [withPacket,if_neg hx,norm_zero,zero_pow (by decide : 2 ≠ 0),ite_self]
    _ = _ := withPacket_event ψ (fun _ => false) (fun x => x a && x b)

end QSampVerif.NativeFixedTranscript

end


