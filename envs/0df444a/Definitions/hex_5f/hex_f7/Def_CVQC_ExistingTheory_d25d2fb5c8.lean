-- Prove2me | Definitions.hex_5f.hex_f7.Def_CVQC_ExistingTheory_d25d2fb5c8
-- name    : CVQC_ExistingTheory_d25d2fb5c8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:45:39.869612+00:00
-- url     : https://prove2.me/theorems/5ff7925c-235f-5891-9995-5b4e002e8ebb
-- title:
--   Polynomial-time Steane encoder generation and supporting estimates
-- statement:
--   A clocked two-stack machine generates the explicit concatenated Steane encoder. Its run follows the recursive encoder tree and writes the tuple fields of the layered circuit in order. The same Lean module carries the previously verified expander and polarization results used as reference lemmas later in the protocol proof.
--
--   Lean source files are [QSampVerif_SteaneCompilerMachine](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_SteaneCompilerMachine.lean), [Sol_QSampVerif_lemma_3_18](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Solutions/Sol_QSampVerif_lemma_3_18.lean), [Sol_QSampVerif_lemma_13_10](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Solutions/Sol_QSampVerif_lemma_13_10.lean), [Sol_QSampVerif_lemma_13_11](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Solutions/Sol_QSampVerif_lemma_13_11.lean), [Sol_QSampVerif_lemma_3_16](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Solutions/Sol_QSampVerif_lemma_3_16.lean), [Sol_QSampVerif_lemma_3_15](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Solutions/Sol_QSampVerif_lemma_3_15.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_SteaneCompilerMachine.lean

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

import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime
import Definitions.hex_6d.hex_ac.Def_QSampVerif_E261ClockStackGrowth
import Mathlib
import Definitions.hex_11.hex_3d.Def_QSampVerif_zPhase
import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass
import Definitions.hex_24.hex_fa.Def_QSampVerif_Multigraph
import Definitions.hex_a7.hex_9d.Def_QSampVerif_mggGraph
import Theorems.hex_74.hex_c6.Thm_DetANN_mgg_quadratic_form_bound
import Definitions.hex_3e.hex_fd.Def_QSampVerif_PolarizationHelpers


section
-- LeanCVQC source module Definitions.QSampVerif_SteaneCompilerMachine


/-!
# A polynomial-time machine for the Steane encoder description

The machine represents counters in unary. A preorder traversal stores the
width and number of unvisited siblings in a delimited frame. The running
wire offset counts visited leaves. Each node writes the eighteen relocated
base gates. To write a wire index, the machine emits the offset, a small
fixed multiple of the child width, and the input-wire shift, preserving the
three counters. The proof bounds valid traversals and uses a verified clock
to obtain a total polynomial-time computation on binary strings.
-/

set_option autoImplicit false

namespace QSampVerif.Steane.CompilerMachine

open QAlgorithms QAlgorithms.Complexity StateTransition Turing Turing.TM2 UnaryTM2

inductive Stack where
  | input | output | wireCode | circCode | width | stride | offset | shift | scratch
  | headerFuel | wireFuel | frames
  deriving DecidableEq

private instance cvqcPrivate1_instFintypeStack : Fintype Stack where
  elems := {.input, .output, .wireCode, .circCode, .width, .stride, .offset, .shift,
    .scratch, .headerFuel, .wireFuel, .frames}
  complete x := by cases x <;> decide

inductive Label where
  | start | countInput | countWire | emitHeader
  | enter | testStride | copyStride | makeShift | emitGate (g : Fin 18)
  | arg (g : Fin 18) (second : Bool) (stage : Fin 6)
  | clearShift | copyWidth | restoreWidth
  | returnCount (r : Fin 7) | returnDiscard | returnWidth (r : Fin 7) | returnRestore (r : Fin 7)
  | reverseCircuit | reverseWire | halt
  deriving DecidableEq, Fintype

private abbrev cvqcPrivate1_Cmd := UnaryTM2.Stmt Stack Label
private abbrev cvqcPrivate1_Config := UnaryTM2.Cfg Stack Label
private abbrev cvqcPrivate1_Store := UnaryTM2.Stacks Stack

private def cvqcPrivate1_bitsAt (dest : Stack) (s : Str) : List (Stack × Bool) := s.map fun b => (dest, b)

private def cvqcPrivate1_trueAt (dest : Stack) (n : ℕ) : List (Stack × Bool) := List.replicate n (dest, true)

private def cvqcPrivate1_gate (g : Fin 18) : Instr 7 :=
  (baseEncoder.get (Fin.cast (show 18 = baseEncoder.length by decide) g)).headD (.h 0)

private def cvqcPrivate1_tag (g : Fin 18) : ℕ :=
  match cvqcPrivate1_gate g with
  | .h _ => 0
  | .s _ => 1
  | .t _ => 2
  | .x _ => 3
  | .cnot .. => 4

private def cvqcPrivate1_argumentWire (g : Fin 18) (second : Bool) : Fin 7 :=
  match cvqcPrivate1_gate g with
  | .h i | .s i | .t i | .x i => i
  | .cnot i j _ => if second then j else i

private def cvqcPrivate1_returnForArgument (g : Fin 18) (second : Bool) : Label :=
  if cvqcPrivate1_tag g = 4 ∧ second = false then .arg g true 0
  else if h : g.val + 1 < 18 then .emitGate ⟨g.val + 1, h⟩ else .clearShift

private def cvqcPrivate1_beginFrame (r : ℕ) (next : Label) : cvqcPrivate1_Cmd :=
  write ((.frames, false) :: cvqcPrivate1_trueAt .frames r) (jump next)

private def cvqcPrivate1_argSource (s : Fin 6) : Stack :=
  if s = 0 then .offset else if s = 2 then .width else if s = 4 then .shift else .scratch

private def cvqcPrivate1_argWrites (g : Fin 18) (second : Bool) (s : Fin 6) : List (Stack × Bool) :=
  if s = 0 ∨ s = 4 then (.scratch, true) :: cvqcPrivate1_trueAt .circCode 2
  else if s = 1 then [(.offset, true)]
  else if s = 2 then (.scratch, true) :: cvqcPrivate1_trueAt .circCode (2 * (cvqcPrivate1_argumentWire g second).val)
  else if s = 3 then [(.width, true)]
  else [(.shift, true)]

private def cvqcPrivate1_argDone (g : Fin 18) (second : Bool) (s : Fin 6) : cvqcPrivate1_Cmd :=
  if h : s.val + 1 < 6 then jump (.arg g second ⟨s.val + 1, h⟩)
  else write (cvqcPrivate1_bitsAt .circCode [true, false]) (jump (cvqcPrivate1_returnForArgument g second))

private def cvqcPrivate1_program : Label → cvqcPrivate1_Cmd
  | .start => onPop .input (fun _ => write [(.width, true)] (jump .countInput)) (jump .countInput)
  | .countInput => sweep .input (fun _ => [(.width, true), (.headerFuel, true), (.wireFuel, true)])
      .countInput (jump .countWire)
  | .countWire => divide .wireFuel 3 (cvqcPrivate1_trueAt .wireCode 2) .countWire
      (write [(.wireCode, false)] (jump .emitHeader))
  | .emitHeader => sweep .headerFuel (fun _ => cvqcPrivate1_trueAt .circCode 6) .emitHeader
      (write (cvqcPrivate1_bitsAt .circCode [true, false]) (jump .enter))
  | .enter => divide .width 7 [(.stride, true)] .enter (jump .testStride)
  | .testStride => .peek .stride (fun _ x => x) (.branch Option.isSome (jump .copyStride)
      (write [(.offset, true)] (jump (.returnCount 0))))
  | .copyStride => sweep .stride (fun _ => [(.width, true), (.scratch, true)]) .copyStride
      (onPop .scratch (fun _ => jump .makeShift) (jump .makeShift))
  | .makeShift => divide .scratch 3 [(.shift, true)] .makeShift (jump (.emitGate 0))
  | .emitGate g => write (cvqcPrivate1_bitsAt .circCode (padEnc (encNat 1 ++ encNat (cvqcPrivate1_tag g))))
      (jump (.arg g false 0))
  | .arg g second stage => sweep (cvqcPrivate1_argSource stage) (fun _ => cvqcPrivate1_argWrites g second stage)
      (.arg g second stage) (cvqcPrivate1_argDone g second stage)
  | .clearShift => sweep .shift (fun _ => []) .clearShift
      (write [(.frames, false)] (jump .copyWidth))
  | .copyWidth => sweep .width (fun _ => [(.frames, true), (.scratch, true)]) .copyWidth
      (cvqcPrivate1_beginFrame 6 .restoreWidth)
  | .restoreWidth => sweep .scratch (fun _ => [(.width, true)]) .restoreWidth (jump .enter)
  | .returnCount r => countUnary .frames Label.returnCount (fun r => r + 1)
      (fun r => if r = 0 then jump .returnDiscard else jump (.returnWidth r))
      (fun _ => write [(.circCode, false)] (jump .reverseCircuit)) r
  | .returnDiscard => scanUnary .frames [] .returnDiscard (jump (.returnCount 0))
  | .returnWidth r => scanUnary .frames [(.width, true), (.scratch, true)] (.returnWidth r)
      (write [(.frames, false)] (jump (.returnRestore r)))
  | .returnRestore r => sweep .scratch (fun _ => [(.frames, true)]) (.returnRestore r)
      (cvqcPrivate1_beginFrame (r.val - 1) .enter)
  | .reverseCircuit => sweep .circCode (fun bit => [(.output, bit)]) .reverseCircuit (jump .reverseWire)
  | .reverseWire => sweep .wireCode (fun bit => [(.output, bit)]) .reverseWire (jump .halt)
  | .halt => .load (fun _ => none) .halt

private def cvqcPrivate1_initial (s : Str) : cvqcPrivate1_Config := cfg .start (Function.update (fun _ => []) .input s)

private abbrev cvqcPrivate1_Run (a b : cvqcPrivate1_Config) (time : ℕ) :=
  EvalsToInTime (TM2.step cvqcPrivate1_program) a (some b) time

private def cvqcPrivate1_appendCircuit (S : cvqcPrivate1_Store) (bits : Str) : cvqcPrivate1_Store :=
  Function.update S .circCode (bits.reverse ++ S .circCode)

private lemma cvqcPrivate1_appendCircuit_append (S : cvqcPrivate1_Store) (a b : Str) :
    cvqcPrivate1_appendCircuit (cvqcPrivate1_appendCircuit S a) b = cvqcPrivate1_appendCircuit S (a ++ b) := by
  funext key
  by_cases h : key = .circCode <;> simp [cvqcPrivate1_appendCircuit, h, List.reverse_append, List.append_assoc]

private lemma cvqcPrivate1_deposit_bitsAt (dest : Stack) (bits : Str) (S : cvqcPrivate1_Store) :
    deposit (cvqcPrivate1_bitsAt dest bits) S = Function.update S dest (bits.reverse ++ S dest) := by
  funext k
  by_cases h : k = dest
  · subst k
    simp [cvqcPrivate1_bitsAt, deposit_apply, List.filterMap_map]
  · simp [cvqcPrivate1_bitsAt, deposit_apply, List.filterMap_map, h, Ne.symm h]

private def cvqcPrivate1_frame (remaining width : ℕ) (tail : Str) : Str :=
  unary remaining ++ false :: (unary width ++ false :: tail)

private lemma cvqcPrivate1_beginFrame_stepAux (r : ℕ) (next : Label) (localState : Option Bool) (S : cvqcPrivate1_Store) :
    stepAux (cvqcPrivate1_beginFrame r next) localState S =
      cfg next (Function.update S .frames (unary r ++ false :: S .frames)) := by
  have hBits : ((Stack.frames, false) :: cvqcPrivate1_trueAt .frames r) = cvqcPrivate1_bitsAt .frames (false :: unary r) := by
    simp [cvqcPrivate1_trueAt, cvqcPrivate1_bitsAt, unary]
  rw [cvqcPrivate1_beginFrame, hBits, stepAux_write, stepAux_jump, cvqcPrivate1_deposit_bitsAt]
  simp [unary, List.append_assoc]

private lemma cvqcPrivate1_iterate_returnCount (r : ℕ) (h : r < 7) :
    (fun x : Fin 7 => x + 1)^[r] 0 = ⟨r, h⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply Fin.ext
    exact Nat.mod_eq_of_lt h

private def cvqcPrivate1_countFrameRun (remaining width : ℕ) (bound : remaining < 7)
    (tail : Str) (S : cvqcPrivate1_Store) (hFrames : S .frames = cvqcPrivate1_frame remaining width tail) :
    cvqcPrivate1_Run (cfg (.returnCount 0) S)
      (cfg (if remaining = 0 then .returnDiscard else .returnWidth ⟨remaining, bound⟩)
        (Function.update S .frames (unary width ++ false :: tail))) (remaining + 1) := by
  let done (r : Fin 7) : cvqcPrivate1_Cmd := if r = 0 then jump .returnDiscard else jump (.returnWidth r)
  let exhausted (_ : Fin 7) : cvqcPrivate1_Cmd := write [(.circCode, false)] (jump .reverseCircuit)
  have h := countUnaryExecution cvqcPrivate1_program .frames Label.returnCount (fun r => r + 1)
    done exhausted (fun r => by rfl) 0 S remaining (unary width ++ false :: tail) hFrames
  rw [cvqcPrivate1_iterate_returnCount remaining bound] at h
  have hZero : (⟨remaining, bound⟩ : Fin 7) = 0 ↔ remaining = 0 := Fin.ext_iff
  by_cases hr : remaining = 0
  · simpa only [done, hZero, if_pos hr, stepAux_jump] using h
  · simpa only [done, hZero, if_neg hr, stepAux_jump] using h

private def cvqcPrivate1_discardFrameRun (width : ℕ) (tail : Str) (S : cvqcPrivate1_Store)
    (hFrames : S .frames = unary width ++ false :: tail) :
    cvqcPrivate1_Run (cfg .returnDiscard S) (cfg (.returnCount 0) (Function.update S .frames tail)) (width + 1) := by
  have h := scanUnaryExecution cvqcPrivate1_program .frames [] .returnDiscard (jump (.returnCount 0))
    rfl (by simp) S width tail hFrames
  simpa only [List.flatten_replicate_nil, deposit, List.foldl_nil, stepAux_jump] using h

private def cvqcPrivate1_returnWidthData (S : cvqcPrivate1_Store) (width : ℕ) (tail : Str) : cvqcPrivate1_Store :=
  Function.update (Function.update (Function.update S .frames (false :: tail))
    .width (unary width)) .scratch (unary width)

private def cvqcPrivate1_readFrameWidthRun (r : Fin 7) (width : ℕ) (tail : Str) (S : cvqcPrivate1_Store)
    (hFrames : S .frames = unary width ++ false :: tail) (hWidth : S .width = [])
    (hScratch : S .scratch = []) :
    cvqcPrivate1_Run (cfg (.returnWidth r) S) (cfg (.returnRestore r) (cvqcPrivate1_returnWidthData S width tail)) (width + 1) := by
  let letters : List (Stack × Bool) := [(.width, true), (.scratch, true)]
  let done : cvqcPrivate1_Cmd := write [(.frames, false)] (jump (.returnRestore r))
  have hLetters : ∀ lt ∈ letters, lt.1 ≠ Stack.frames := by
    simp [letters]
  have h := scanUnaryExecution cvqcPrivate1_program .frames letters (.returnWidth r) done
    rfl hLetters S width tail hFrames
  let S' := deposit (List.replicate width letters).flatten (Function.update S .frames tail)
  change cvqcPrivate1_Run (cfg (.returnWidth r) S) (stepAux done (some false) S') (width + 1) at h
  have hData : deposit [(.frames, false)] S' = cvqcPrivate1_returnWidthData S width tail := by
    change Function.update S' .frames (false :: S' .frames) = cvqcPrivate1_returnWidthData S width tail
    funext stack
    cases stack <;>
      simp [S', letters, cvqcPrivate1_returnWidthData, deposit_replicate_apply, hWidth, hScratch, unary]
  rw [show stepAux done (some false) S' =
      cfg (.returnRestore r) (deposit [(.frames, false)] S') by
    simp [done, stepAux_write, stepAux_jump], hData] at h
  exact h

private def cvqcPrivate1_returnedFrameData (S : cvqcPrivate1_Store) (remaining width : ℕ) (tail : Str) : cvqcPrivate1_Store :=
  Function.update (Function.update S .frames (cvqcPrivate1_frame remaining width tail)) .width (unary width)

private def cvqcPrivate1_restoreFrameRun (r : Fin 7) (width : ℕ) (tail : Str) (S : cvqcPrivate1_Store)
    (hScratch : S .scratch = []) :
    cvqcPrivate1_Run (cfg (.returnRestore r) (cvqcPrivate1_returnWidthData S width tail))
      (cfg .enter (cvqcPrivate1_returnedFrameData S (r.val - 1) width tail)) (width + 1) := by
  let S₀ := cvqcPrivate1_returnWidthData S width tail
  let letters : Bool → List (Stack × Bool) := fun _ => [(.frames, true)]
  have hLetters : ∀ b lt, lt ∈ letters b → lt.1 ≠ Stack.scratch := by
    simp [letters]
  have h := sweepExecution cvqcPrivate1_program .scratch letters (.returnRestore r) (cvqcPrivate1_beginFrame (r.val - 1) .enter)
    rfl hLetters S₀
  have hSrc : S₀ .scratch = unary width := by simp [S₀, cvqcPrivate1_returnWidthData]
  rw [hSrc] at h
  let S' := deposit ((unary width).flatMap letters) (Function.update S₀ .scratch [])
  have hStore : S' = Function.update (Function.update S .width (unary width))
      .frames (unary width ++ false :: tail) := by
    funext stack
    unfold S'
    rw [deposit_flatMap_apply]
    cases stack <;> simp [S₀, letters, cvqcPrivate1_returnWidthData, unary, hScratch, List.flatMap_replicate]
  have hData : Function.update S' .frames (unary (r.val - 1) ++ false :: S' .frames) =
      cvqcPrivate1_returnedFrameData S (r.val - 1) width tail := by
    rw [hStore]
    funext stack
    cases stack <;> simp [cvqcPrivate1_returnedFrameData, cvqcPrivate1_frame]
  change cvqcPrivate1_Run (cfg (.returnRestore r) S₀)
    (stepAux (cvqcPrivate1_beginFrame (r.val - 1) .enter) none S') ((unary width).length + 1) at h
  rw [cvqcPrivate1_beginFrame_stepAux, hData] at h
  simpa only [unary, List.length_replicate] using h

/-- Return to the next sibling, or remove a frame when its last child has returned. -/
private def cvqcPrivate1_frameReturnRun (remaining width : ℕ) (bound : remaining < 7)
    (tail : Str) (S : cvqcPrivate1_Store) (hFrames : S .frames = cvqcPrivate1_frame remaining width tail)
    (hWidth : S .width = []) (hScratch : S .scratch = []) :
    cvqcPrivate1_Run (cfg (.returnCount 0) S)
      (if remaining = 0 then cfg (.returnCount 0) (Function.update S .frames tail)
        else cfg .enter (cvqcPrivate1_returnedFrameData S (remaining - 1) width tail))
      (remaining + 1 + 2 * (width + 1)) := by
  have hCount := cvqcPrivate1_countFrameRun remaining width bound tail S hFrames
  let S₀ := Function.update S .frames (unary width ++ false :: tail)
  by_cases hLast : remaining = 0
  · simp only [hLast, if_true] at hCount ⊢
    have hDiscard := cvqcPrivate1_discardFrameRun width tail S₀ (Function.update_self _ _ _)
    have hData : Function.update S₀ .frames tail = Function.update S .frames tail :=
      Function.update_idem _ _ _
    rw [hData] at hDiscard
    exact weaken (thenRun hCount hDiscard) (by omega)
  · simp only [hLast, if_false] at hCount ⊢
    let r : Fin 7 := ⟨remaining, bound⟩
    have hRead := cvqcPrivate1_readFrameWidthRun r width tail S₀ (Function.update_self _ _ _)
      (by simpa [S₀] using hWidth) (by simpa [S₀] using hScratch)
    have hRestore := cvqcPrivate1_restoreFrameRun r width tail S₀ (by simpa [S₀] using hScratch)
    have hData : cvqcPrivate1_returnedFrameData S₀ (r.val - 1) width tail =
        cvqcPrivate1_returnedFrameData S (remaining - 1) width tail := by
      simp [cvqcPrivate1_returnedFrameData, S₀, r, Function.update_idem]
    rw [hData] at hRestore
    exact weaken (thenRun (thenRun hCount hRead) hRestore) (by omega)

/-- Save a child's width and six remaining sibling jobs, then enter the first child. -/
private def cvqcPrivate1_pushFrameRun (width : ℕ) (tail : Str) (S : cvqcPrivate1_Store)
    (hFrames : S .frames = false :: tail) (hWidth : S .width = unary width)
    (hScratch : S .scratch = []) :
    cvqcPrivate1_Run (cfg .copyWidth S) (cfg .enter (Function.update S .frames (cvqcPrivate1_frame 6 width tail)))
      (2 * (width + 1)) := by
  let letters : Bool → List (Stack × Bool) := fun _ => [(.frames, true), (.scratch, true)]
  have hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ Stack.width := by simp [letters]
  have hFirst := sweepExecution cvqcPrivate1_program .width letters .copyWidth (cvqcPrivate1_beginFrame 6 .restoreWidth)
    rfl hLetters S
  rw [hWidth] at hFirst
  let S' := deposit ((unary width).flatMap letters) (Function.update S .width [])
  let S₁ := Function.update (Function.update (Function.update S .width [])
    .frames (cvqcPrivate1_frame 6 width tail)) .scratch (unary width)
  have hStore : S' = Function.update (Function.update (Function.update S .width [])
      .frames (unary width ++ false :: tail)) .scratch (unary width) := by
    funext stack
    unfold S'
    rw [deposit_flatMap_apply]
    cases stack <;> simp [letters, unary, hFrames, hScratch, List.flatMap_replicate]
  have hFirstData : Function.update S' .frames (unary 6 ++ false :: S' .frames) = S₁ := by
    rw [hStore]
    funext stack
    cases stack <;> simp [S₁, cvqcPrivate1_frame]
  change cvqcPrivate1_Run (cfg .copyWidth S)
    (stepAux (cvqcPrivate1_beginFrame 6 .restoreWidth) none S') ((unary width).length + 1) at hFirst
  rw [cvqcPrivate1_beginFrame_stepAux, hFirstData] at hFirst
  let restoreLetters : Bool → List (Stack × Bool) := fun _ => [(.width, true)]
  have hRestoreLetters : ∀ bit lt, lt ∈ restoreLetters bit → lt.1 ≠ Stack.scratch := by
    simp [restoreLetters]
  have hRestore := sweepExecution cvqcPrivate1_program .scratch restoreLetters .restoreWidth (jump .enter)
    rfl hRestoreLetters S₁
  have hSrc : S₁ .scratch = unary width := by simp [S₁]
  rw [hSrc] at hRestore
  let S₂ := deposit ((unary width).flatMap restoreLetters) (Function.update S₁ .scratch [])
  have hRestoreData : S₂ = Function.update S .frames (cvqcPrivate1_frame 6 width tail) := by
    funext stack
    unfold S₂
    rw [deposit_flatMap_apply]
    cases stack <;> simp [S₁, restoreLetters, unary, hWidth, hScratch, List.flatMap_replicate]
  change cvqcPrivate1_Run (cfg .restoreWidth S₁) (stepAux (jump .enter) none S₂) ((unary width).length + 1) at hRestore
  rw [stepAux_jump, hRestoreData] at hRestore
  simpa only [unary, List.length_replicate, Nat.two_mul] using thenRun hFirst hRestore

/-- After returning from the entire tree, terminate the second tuple field. -/
private def cvqcPrivate1_emptyFramesRun (S : cvqcPrivate1_Store) (hFrames : S .frames = []) :
    cvqcPrivate1_Run (cfg (.returnCount 0) S)
      (cfg .reverseCircuit (Function.update S .circCode (false :: S .circCode))) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate1_program (.returnCount 0)) none S) = _
  rw [cvqcPrivate1_program, countUnary, stepAux_onPop, hFrames, stepAux_write, stepAux_jump]
  rfl

private def cvqcPrivate1_reverseFieldRun (source : Stack) (hSource : source ≠ .output)
    (again next : Label) (hProgram : cvqcPrivate1_program again =
      sweep source (fun bit => [(.output, bit)]) again (jump next)) (S : cvqcPrivate1_Store) :
    cvqcPrivate1_Run (cfg again S) (cfg next
      (Function.update (Function.update S source []) .output ((S source).reverse ++ S .output)))
      ((S source).length + 1) := by
  let letters : Bool → List (Stack × Bool) := fun bit => [(.output, bit)]
  have hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source := by
    simp [letters, Ne.symm hSource]
  have h := sweepExecution cvqcPrivate1_program source letters again (jump next) hProgram hLetters S
  rw [stepAux_jump] at h
  have hData : deposit ((S source).flatMap letters) (Function.update S source []) =
      Function.update (Function.update S source []) .output ((S source).reverse ++ S .output) := by
    funext key
    rw [deposit_flatMap_apply]
    by_cases hk : key = .output
    · subst key
      simp [letters, Ne.symm hSource]
    · simp [letters, hk, Ne.symm hk]
  rw [hData] at h
  exact h

private def cvqcPrivate1_finished (S : cvqcPrivate1_Store) : cvqcPrivate1_Config :=
  ⟨none, none, Function.update (Function.update (Function.update S .circCode []) .wireCode [])
    .output ((S .wireCode).reverse ++ (S .circCode).reverse ++ S .output)⟩

/-- Restore both fields to forward order and halt. -/
private def cvqcPrivate1_finishEncoderRun (S : cvqcPrivate1_Store) :
    cvqcPrivate1_Run (cfg .reverseCircuit S) (cvqcPrivate1_finished S)
      ((S .circCode).length + 1 + ((S .wireCode).length + 1) + 1) := by
  let S₁ := Function.update (Function.update S .circCode []) .output
    ((S .circCode).reverse ++ S .output)
  let S₂ := Function.update (Function.update S₁ .wireCode []) .output
    ((S₁ .wireCode).reverse ++ S₁ .output)
  have hCircuit := cvqcPrivate1_reverseFieldRun .circCode (by decide) .reverseCircuit .reverseWire rfl S
  have hWire := cvqcPrivate1_reverseFieldRun .wireCode (by decide) .reverseWire .halt rfl S₁
  have hWireSize : S₁ .wireCode = S .wireCode := by simp [S₁]
  have hData : S₂ = (cvqcPrivate1_finished S).stk := by
    funext stack
    cases stack <;> simp [S₂, S₁, cvqcPrivate1_finished, List.append_assoc]
  have hHalt : TM2.step cvqcPrivate1_program (cfg .halt S₂) = some (cvqcPrivate1_finished S) := by
    change some (⟨none, none, S₂⟩ : cvqcPrivate1_Config) = _
    rw [hData]
    rfl
  have h := thenRun (thenRun hCircuit hWire) (oneStep hHalt)
  simpa only [hWireSize] using h

private def cvqcPrivate1_closedFields (S : cvqcPrivate1_Store) : cvqcPrivate1_Config :=
  cvqcPrivate1_finished (Function.update S .circCode (false :: S .circCode))

private lemma cvqcPrivate1_closedFields_output (S : cvqcPrivate1_Store) (hOutput : S .output = []) :
    (cvqcPrivate1_closedFields S).stk .output =
      (S .wireCode).reverse ++ (S .circCode).reverse ++ [false] := by
  simp [cvqcPrivate1_closedFields, cvqcPrivate1_finished, hOutput, List.append_assoc]

/-- Finish after the root has returned. The remaining work is proportional to the output. -/
private def cvqcPrivate1_finishRootRun (S : cvqcPrivate1_Store) (hEmpty : S .frames = []) (hOutput : S .output = []) :
    cvqcPrivate1_Run (cfg (.returnCount 0) S) (cvqcPrivate1_closedFields S) (((cvqcPrivate1_closedFields S).stk .output).length + 4) := by
  let S₁ := Function.update S .circCode (false :: S .circCode)
  have hStart := cvqcPrivate1_emptyFramesRun S hEmpty
  have hEnd := cvqcPrivate1_finishEncoderRun S₁
  have h := thenRun hStart hEnd
  change cvqcPrivate1_Run _ (cvqcPrivate1_closedFields S) _ at h
  apply weaken h
  rw [cvqcPrivate1_closedFields_output S hOutput]
  simp [S₁]
  omega

/-- Convert a bounded run to the witness shape used by the clocking theorem. -/
private theorem cvqcPrivate1_runClockWitness {start stop : cvqcPrivate1_Config} {bound : ℕ}
    (hRun : cvqcPrivate1_Run start stop bound) (hStart : start.l.isSome = true) (hStop : stop.l = none) :
    ∃ t ≤ bound, (flip bind (TM2.step cvqcPrivate1_program))^[t + 1] (some start) = some stop := by
  have hPos : hRun.steps ≠ 0 := by
    intro hZero
    have hSame : start = stop := by
      have he := hRun.evals_in_steps
      rw [hZero] at he
      exact Option.some.inj he
    simp [hSame, hStop] at hStart
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  refine ⟨t, ?_, ?_⟩
  · have hB := hRun.steps_le_m
    omega
  · have he := hRun.evals_in_steps
    rw [ht] at he
    exact he

private def cvqcPrivate1_fixedWrite (label next : Label) (letters : List (Stack × Bool))
    (hProg : cvqcPrivate1_program label = write letters (jump next)) (S : cvqcPrivate1_Store) :
    cvqcPrivate1_Run (cfg label S) (cfg next (deposit letters S)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate1_program label) none S) = _
  rw [hProg, stepAux_write, stepAux_jump]

private def cvqcPrivate1_fixedSweep (source : Stack) (letters : List (Stack × Bool)) (again done : Label)
    (tail : List (Stack × Bool)) (hProg : cvqcPrivate1_program again = sweep source (fun _ => letters) again
      (write tail (jump done))) (hLetters : ∀ x ∈ letters, x.1 ≠ source)
    (S : cvqcPrivate1_Store) (n : ℕ) (hS : S source = unary n) :
    cvqcPrivate1_Run (cfg again S) (cfg done (deposit tail
      (deposit (List.replicate n letters).flatten (Function.update S source [])))) (n + 1) := by
  have h := sweepExecution cvqcPrivate1_program source (fun _ => letters) again (write tail (jump done))
    hProg (fun _ => hLetters) S
  simpa only [hS, unary, List.length_replicate, List.flatMap_replicate, stepAux_write, stepAux_jump] using h

private lemma cvqcPrivate1_componentLetters_mem (copies : ℕ) (x : Stack × Bool)
    (hx : x ∈ (.scratch, true) :: cvqcPrivate1_trueAt .circCode copies) : x.1 = .scratch ∨ x.1 = .circCode := by
  have h := List.mem_cons.1 hx
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (congrArg Prod.fst (List.eq_of_mem_replicate h))

private lemma cvqcPrivate1_componentDeposit (src : Stack) (hScratch : src ≠ .scratch) (hCircuit : src ≠ .circCode)
    (copies n : ℕ) (S : cvqcPrivate1_Store) (hs : S .scratch = []) :
    deposit (List.replicate n ((.scratch, true) :: cvqcPrivate1_trueAt .circCode copies)).flatten
      (Function.update S src []) =
      Function.update (Function.update (cvqcPrivate1_appendCircuit S (unary (n * copies))) src []) .scratch (unary n) := by
  funext k
  rw [deposit_replicate_apply]
  by_cases hS : k = .scratch
  · subst k
    simp [cvqcPrivate1_appendCircuit, cvqcPrivate1_trueAt, Ne.symm hScratch, hs, unary]
  · by_cases hC : k = .circCode
    · subst k
      simp [cvqcPrivate1_appendCircuit, cvqcPrivate1_trueAt, Ne.symm hCircuit, unary]
    · by_cases hk : k = src
      · subst k
        simp [cvqcPrivate1_appendCircuit, cvqcPrivate1_trueAt, hScratch, Ne.symm hScratch, Ne.symm hCircuit]
      · simp [cvqcPrivate1_appendCircuit, cvqcPrivate1_trueAt, hk, hS, hC, Ne.symm hS, Ne.symm hC]

private lemma cvqcPrivate1_componentRestore (src : Stack) (hScratch : src ≠ .scratch)
    (n : ℕ) (S : cvqcPrivate1_Store) (hsrc : S src = unary n) (hs : S .scratch = []) :
    deposit (List.replicate n [(src, true)]).flatten
      (Function.update (Function.update (Function.update S src []) .scratch (unary n)) .scratch []) = S := by
  funext k
  rw [deposit_replicate_apply]
  by_cases hk : k = src
  · subst k
    simp [hScratch, hsrc, unary]
  · by_cases hks : k = .scratch
    · subst k
      simp [hScratch, hs]
    · simp [hk, hks, Ne.symm hk]

private def cvqcPrivate1_componentRun (src : Stack) (hScratch : src ≠ .scratch) (hCircuit : src ≠ .circCode)
    (copies : ℕ) (emitting restore next : Label) (tail : Str)
    (hEmit : cvqcPrivate1_program emitting = sweep src (fun _ => (.scratch, true) :: cvqcPrivate1_trueAt .circCode copies)
      emitting (jump restore))
    (hRestore : cvqcPrivate1_program restore = sweep .scratch (fun _ => [(src, true)]) restore
      (write (cvqcPrivate1_bitsAt .circCode tail) (jump next)))
    (S : cvqcPrivate1_Store) (n : ℕ) (hsrc : S src = unary n) (hs : S .scratch = []) :
    cvqcPrivate1_Run (cfg emitting S) (cfg next (cvqcPrivate1_appendCircuit S (unary (n * copies) ++ tail)))
      ((n + 1) + (n + 1)) := by
  let S' := cvqcPrivate1_appendCircuit S (unary (n * copies))
  let S₁ := Function.update (Function.update S' src []) .scratch (unary n)
  have hFirst := cvqcPrivate1_fixedSweep src ((.scratch, true) :: cvqcPrivate1_trueAt .circCode copies) emitting restore []
    hEmit (fun x hx => (cvqcPrivate1_componentLetters_mem copies x hx).elim (fun h => by simpa [h] using hScratch.symm)
      (fun h => by simpa [h] using hCircuit.symm)) S n hsrc
  change cvqcPrivate1_Run (cfg emitting S) (cfg restore
    (deposit (List.replicate n ((.scratch, true) :: cvqcPrivate1_trueAt .circCode copies)).flatten
      (Function.update S src []))) (n + 1) at hFirst
  rw [cvqcPrivate1_componentDeposit src hScratch hCircuit copies n S hs] at hFirst
  have hSecond := cvqcPrivate1_fixedSweep .scratch [(src, true)] restore next (cvqcPrivate1_bitsAt .circCode tail)
    hRestore (fun x hx => by
      have h : x = (src, true) := List.mem_singleton.1 hx
      rw [h]
      exact hScratch) S₁ n (Function.update_self ..)
  have hSrc' : S' src = unary n := by simp [S', cvqcPrivate1_appendCircuit, hCircuit, hsrc]
  have hs' : S' .scratch = [] := by simp [S', cvqcPrivate1_appendCircuit, hs]
  change cvqcPrivate1_Run (cfg restore S₁) (cfg next (deposit (cvqcPrivate1_bitsAt .circCode tail)
    (deposit (List.replicate n [(src, true)]).flatten
      (Function.update (Function.update (Function.update S' src []) .scratch (unary n)) .scratch []))))
    (n + 1) at hSecond
  rw [cvqcPrivate1_componentRestore src hScratch n S' hSrc' hs', cvqcPrivate1_deposit_bitsAt] at hSecond
  change cvqcPrivate1_Run (cfg restore S₁) (cfg next (cvqcPrivate1_appendCircuit S' tail)) (n + 1) at hSecond
  exact (cvqcPrivate1_appendCircuit_append S _ tail) ▸ thenRun hFirst hSecond

private lemma cvqcPrivate1_padEnc_encNat (n : ℕ) : padEnc (encNat n) = unary (2 * n) ++ [true, false] := by
  simp only [padEnc, encNat, List.flatMap_append, List.flatMap_replicate,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (List.replicate n (List.replicate 2 true)).flatten ++ [true, false] =
    unary (2 * n) ++ [true, false]
  rw [List.flatten_replicate_replicate, Nat.mul_comm]
  rfl

private lemma cvqcPrivate1_argBytes (o k d i : ℕ) :
    unary (o * 2) ++ unary (k * (2 * i)) ++ (unary (d * 2) ++ [true, false]) =
      padEnc (encNat (o + i * k + d)) := by
  simp only [cvqcPrivate1_padEnc_encNat, unary, ← List.append_assoc, List.replicate_append_replicate]
  congr 2
  ring

private def cvqcPrivate1_argRun (g : Fin 18) (second : Bool) (S : cvqcPrivate1_Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    cvqcPrivate1_Run (cfg (.arg g second 0) S)
      (cfg (cvqcPrivate1_returnForArgument g second)
        (cvqcPrivate1_appendCircuit S (padEnc (encNat (o + (cvqcPrivate1_argumentWire g second).val * k + d)))))
      (2 * (o + k + d) + 6) := by
  let S₁ := cvqcPrivate1_appendCircuit S (unary (o * 2))
  let S₂ := cvqcPrivate1_appendCircuit S₁ (unary (k * (2 * (cvqcPrivate1_argumentWire g second).val)))
  have hO := cvqcPrivate1_componentRun .offset (by decide) (by decide) 2
    (.arg g second 0) (.arg g second 1) (.arg g second 2) [] rfl rfl S o ho hs
  simp only [List.append_nil] at hO
  have hK := cvqcPrivate1_componentRun .width (by decide) (by decide) (2 * (cvqcPrivate1_argumentWire g second).val)
    (.arg g second 2) (.arg g second 3) (.arg g second 4) [] rfl rfl S₁ k
    (by simpa [S₁, cvqcPrivate1_appendCircuit] using hk) (by simpa [S₁, cvqcPrivate1_appendCircuit] using hs)
  simp only [List.append_nil] at hK
  have hD := cvqcPrivate1_componentRun .shift (by decide) (by decide) 2
    (.arg g second 4) (.arg g second 5) (cvqcPrivate1_returnForArgument g second) [true, false] rfl rfl S₂ d
    (by simpa [S₂, S₁, cvqcPrivate1_appendCircuit] using hd) (by simpa [S₂, S₁, cvqcPrivate1_appendCircuit] using hs)
  have h := thenRun (thenRun hO hK) hD
  simp only [S₂, S₁, cvqcPrivate1_appendCircuit_append, List.append_assoc] at h
  have hBytes := cvqcPrivate1_argBytes o k d (cvqcPrivate1_argumentWire g second).val
  simp only [List.append_assoc] at hBytes
  rw [hBytes] at h
  exact weaken h (by omega)

private def cvqcPrivate1_nextGate (g : Fin 18) : Label :=
  if h : g.val + 1 < 18 then .emitGate ⟨g.val + 1, h⟩ else .clearShift

private def cvqcPrivate1_wireEncoding (o k d : ℕ) (q : Fin 7) : Str := encNat (o + q.val * k + d)

private def cvqcPrivate1_gateCode (o k d : ℕ) (g : Fin 18) : Str :=
  encNat 1 ++ encNat (cvqcPrivate1_tag g) ++ cvqcPrivate1_wireEncoding o k d (cvqcPrivate1_argumentWire g false) ++
    if cvqcPrivate1_tag g = 4 then cvqcPrivate1_wireEncoding o k d (cvqcPrivate1_argumentWire g true) else []

private lemma cvqcPrivate1_padEnc_append (a b : Str) : padEnc (a ++ b) = padEnc a ++ padEnc b :=
  List.flatMap_append

private def cvqcPrivate1_gateRun (g : Fin 18) (S : cvqcPrivate1_Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    cvqcPrivate1_Run (cfg (.emitGate g) S) (cfg (cvqcPrivate1_nextGate g) (cvqcPrivate1_appendCircuit S (padEnc (cvqcPrivate1_gateCode o k d g))))
      (4 * (o + k + d) + 13) := by
  let headBits := padEnc (encNat 1 ++ encNat (cvqcPrivate1_tag g))
  let first := padEnc (cvqcPrivate1_wireEncoding o k d (cvqcPrivate1_argumentWire g false))
  let second := padEnc (cvqcPrivate1_wireEncoding o k d (cvqcPrivate1_argumentWire g true))
  let S₁ := cvqcPrivate1_appendCircuit S headBits
  let S₂ := cvqcPrivate1_appendCircuit S₁ first
  have hHeader := cvqcPrivate1_fixedWrite (.emitGate g) (.arg g false 0) (cvqcPrivate1_bitsAt .circCode headBits) rfl S
  rw [cvqcPrivate1_deposit_bitsAt] at hHeader
  change cvqcPrivate1_Run (cfg (.emitGate g) S) (cfg (.arg g false 0) S₁) 1 at hHeader
  have hFirst := cvqcPrivate1_argRun g false S₁ o k d (by simpa [S₁, cvqcPrivate1_appendCircuit] using ho)
    (by simpa [S₁, cvqcPrivate1_appendCircuit] using hk) (by simpa [S₁, cvqcPrivate1_appendCircuit] using hd)
    (by simpa [S₁, cvqcPrivate1_appendCircuit] using hs)
  change cvqcPrivate1_Run (cfg (.arg g false 0) S₁) (cfg (cvqcPrivate1_returnForArgument g false) S₂)
    (2 * (o + k + d) + 6) at hFirst
  by_cases hTag : cvqcPrivate1_tag g = 4
  · have hNext : cvqcPrivate1_returnForArgument g false = .arg g true 0 := by simp [cvqcPrivate1_returnForArgument, hTag]
    rw [hNext] at hFirst
    have hSecond := cvqcPrivate1_argRun g true S₂ o k d (by simpa [S₂, S₁, cvqcPrivate1_appendCircuit] using ho)
      (by simpa [S₂, S₁, cvqcPrivate1_appendCircuit] using hk) (by simpa [S₂, S₁, cvqcPrivate1_appendCircuit] using hd)
      (by simpa [S₂, S₁, cvqcPrivate1_appendCircuit] using hs)
    have hDone : cvqcPrivate1_returnForArgument g true = cvqcPrivate1_nextGate g := by simp [cvqcPrivate1_returnForArgument, cvqcPrivate1_nextGate]
    change cvqcPrivate1_Run (cfg (.arg g true 0) S₂) (cfg (cvqcPrivate1_returnForArgument g true) (cvqcPrivate1_appendCircuit S₂ second))
      (2 * (o + k + d) + 6) at hSecond
    rw [hDone] at hSecond
    have h := thenRun (thenRun hHeader hFirst) hSecond
    simp only [S₂, S₁, cvqcPrivate1_appendCircuit_append, List.append_assoc] at h
    simp only [headBits, first, second, cvqcPrivate1_padEnc_append, cvqcPrivate1_gateCode, hTag, if_true, List.append_assoc] at h ⊢
    exact weaken h (by omega)
  · have hDone : cvqcPrivate1_returnForArgument g false = cvqcPrivate1_nextGate g := by simp [cvqcPrivate1_returnForArgument, cvqcPrivate1_nextGate, hTag]
    rw [hDone] at hFirst
    have h := thenRun hHeader hFirst
    simp only [S₂, S₁, cvqcPrivate1_appendCircuit_append] at h
    simp only [headBits, first, cvqcPrivate1_padEnc_append, cvqcPrivate1_gateCode, hTag, if_false, List.append_nil, List.append_assoc] at h ⊢
    exact weaken h (by omega)

private def cvqcPrivate1_gatesFrom (o k d start : ℕ) : Str :=
  ((List.finRange 18).drop start).flatMap (cvqcPrivate1_gateCode o k d)

private lemma cvqcPrivate1_gatesFrom_cons (o k d : ℕ) (g : Fin 18) :
    cvqcPrivate1_gatesFrom o k d g.val = cvqcPrivate1_gateCode o k d g ++ cvqcPrivate1_gatesFrom o k d (g.val + 1) := by
  unfold cvqcPrivate1_gatesFrom
  rw [List.drop_eq_getElem_cons (show g.val < (List.finRange 18).length by simp),
    List.getElem_finRange, List.flatMap_cons]
  congr 2

private def cvqcPrivate1_gateRoundsRun (g : Fin 18) (S : cvqcPrivate1_Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    cvqcPrivate1_Run (cfg (.emitGate g) S) (cfg .clearShift (cvqcPrivate1_appendCircuit S (padEnc (cvqcPrivate1_gatesFrom o k d g.val))))
      ((18 - g.val) * (4 * (o + k + d) + 13)) := by
  let S₁ := cvqcPrivate1_appendCircuit S (padEnc (cvqcPrivate1_gateCode o k d g))
  have hGate := cvqcPrivate1_gateRun g S o k d ho hk hd hs
  by_cases hNext : g.val + 1 < 18
  · let next : Fin 18 := ⟨g.val + 1, hNext⟩
    have hNextEq : cvqcPrivate1_nextGate g = .emitGate next := dif_pos hNext
    rw [hNextEq] at hGate
    have hRest := cvqcPrivate1_gateRoundsRun next S₁ o k d (by simpa [S₁, cvqcPrivate1_appendCircuit] using ho)
      (by simpa [S₁, cvqcPrivate1_appendCircuit] using hk) (by simpa [S₁, cvqcPrivate1_appendCircuit] using hd)
      (by simpa [S₁, cvqcPrivate1_appendCircuit] using hs)
    have h := thenRun hGate hRest
    rw [cvqcPrivate1_gatesFrom_cons, cvqcPrivate1_padEnc_append, ← cvqcPrivate1_appendCircuit_append]
    have hTime : 1 + (18 - next.val) = 18 - g.val := by dsimp [next]; omega
    rw [← hTime, Nat.add_mul, one_mul]
    exact h
  · have hEnd : cvqcPrivate1_nextGate g = .clearShift := dif_neg hNext
    rw [hEnd] at hGate
    have hDrop : cvqcPrivate1_gatesFrom o k d (g.val + 1) = [] := by
      unfold cvqcPrivate1_gatesFrom
      have he : 18 ≤ g.val + 1 := by omega
      have ht : (List.finRange 18).length ≤ g.val + 1 := by simpa using he
      rw [List.drop_eq_nil_of_le ht]
      rfl
    have hg : 18 - g.val = 1 := by omega
    rw [cvqcPrivate1_gatesFrom_cons, hDrop, List.append_nil, hg, one_mul]
    exact hGate
termination_by 18 - g.val
decreasing_by omega

private lemma cvqcPrivate1_baseLayers : baseEncoder = List.ofFn (fun g : Fin 18 => [cvqcPrivate1_gate g]) := by
  have hk (g : Fin 18) : baseEncoder.get (Fin.cast (show 18 = baseEncoder.length by decide) g) =
      [cvqcPrivate1_gate g] := by fin_cases g <;> rfl
  have hLen : baseEncoder.length = 18 := by decide
  have he : (List.ofFn fun g : Fin 18 => baseEncoder.get (Fin.cast hLen.symm g)) = baseEncoder := by
    have ho := List.ofFn_get baseEncoder
    exact ho
  simp_rw [hk] at he
  exact he.symm

private lemma cvqcPrivate1_compileBody_cons (v o : ℕ) :
    compileBody (v + 1) o = cvqcPrivate1_gatesFrom o (7 ^ v) ((7 ^ v - 1) / 3) 0 ++
      (List.ofFn fun i : Fin 7 => compileBody v (o + i.val * 7 ^ v)).flatten := by
  rw [compileBody]
  congr 1
  unfold cvqcPrivate1_gatesFrom
  simp only [List.drop_zero]
  change baseEncoder.flatMap (fun l => encStr (l.map fun g => match g with
    | .h i => encNat 0 ++ cvqcPrivate1_wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .s i => encNat 1 ++ cvqcPrivate1_wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .t i => encNat 2 ++ cvqcPrivate1_wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .x i => encNat 3 ++ cvqcPrivate1_wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .cnot i j _ => encNat 4 ++ cvqcPrivate1_wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i ++
        cvqcPrivate1_wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) j)) = _
  rw [cvqcPrivate1_baseLayers, List.ofFn_eq_map, List.flatMap_map]
  congr 1
  funext g
  cases he : cvqcPrivate1_gate g <;> simp [cvqcPrivate1_tag, cvqcPrivate1_argumentWire, he, cvqcPrivate1_gateCode, encStr, List.append_assoc]

private structure cvqcPrivate1_Registers where
  input : Str := []
  output : Str := []
  wireCode : Str := []
  circCode : Str := []
  width : ℕ := 0
  stride : ℕ := 0
  offset : ℕ := 0
  shift : ℕ := 0
  scratch : ℕ := 0
  headerFuel : ℕ := 0
  wireFuel : ℕ := 0
  frames : Str := []

private def cvqcPrivate1_Registers.cvqcPrivate1_store (R : cvqcPrivate1_Registers) : cvqcPrivate1_Store
  | .input => R.input
  | .output => R.output
  | .wireCode => R.wireCode
  | .circCode => R.circCode
  | .width => unary R.width
  | .stride => unary R.stride
  | .offset => unary R.offset
  | .shift => unary R.shift
  | .scratch => unary R.scratch
  | .headerFuel => unary R.headerFuel
  | .wireFuel => unary R.wireFuel
  | .frames => R.frames

private def cvqcPrivate1_fixedDivide (source : Stack) (d : ℕ) (letters : List (Stack × Bool)) (again done : Label)
    (tail : List (Stack × Bool)) (hProg : cvqcPrivate1_program again = divide source d letters again
      (write tail (jump done))) (hd : 0 < d) (hLetters : ∀ x ∈ letters, x.1 ≠ source)
    (S : cvqcPrivate1_Store) (n : ℕ) (hS : S source = unary n) :
    cvqcPrivate1_Run (cfg again S) (cfg done (deposit tail
      (deposit (List.replicate (n / d) letters).flatten (Function.update S source [])))) (n / d + 1) := by
  have h := divideExecution cvqcPrivate1_program source d letters again (write tail (jump done))
    hProg hd hLetters S
  simpa only [hS, unary, List.length_replicate, stepAux_write, stepAux_jump] using h

private def cvqcPrivate1_pushedNode (R : cvqcPrivate1_Registers) : cvqcPrivate1_Registers :=
  {R with shift := 0, frames := cvqcPrivate1_frame 6 R.width R.frames}

/-- Clear the shift and install the frame before visiting a node's first child. -/
private def cvqcPrivate1_closeNodeRun (R : cvqcPrivate1_Registers) (hScratch : R.scratch = 0) :
    cvqcPrivate1_Run (cfg .clearShift R.cvqcPrivate1_store) (cfg .enter (cvqcPrivate1_pushedNode R).cvqcPrivate1_store)
      ((R.shift + 1) + 2 * (R.width + 1)) := by
  let R₁ : cvqcPrivate1_Registers := {R with shift := 0, frames := false :: R.frames}
  have hClear := cvqcPrivate1_fixedSweep .shift [] .clearShift .copyWidth [(.frames, false)] rfl
    (by simp) R.cvqcPrivate1_store R.shift rfl
  have hData : deposit [(.frames, false)] (deposit (List.replicate R.shift []).flatten
      (Function.update R.cvqcPrivate1_store .shift [])) = R₁.cvqcPrivate1_store := by
    simp only [List.flatten_replicate_nil, deposit, List.foldl_nil]
    funext k
    cases k <;> rfl
  rw [hData] at hClear
  have hPush := cvqcPrivate1_pushFrameRun R.width R.frames R₁.cvqcPrivate1_store rfl rfl
    (by simp [R₁, cvqcPrivate1_Registers.cvqcPrivate1_store, hScratch, unary])
  have hEnd : Function.update R₁.cvqcPrivate1_store .frames (cvqcPrivate1_frame 6 R.width R.frames) = (cvqcPrivate1_pushedNode R).cvqcPrivate1_store := by
    funext k
    cases k <;> rfl
  rw [hEnd] at hPush
  exact thenRun hClear hPush

private def cvqcPrivate1_resumedNode (R : cvqcPrivate1_Registers) (remaining width : ℕ) (tail : Str) : cvqcPrivate1_Registers :=
  { R with
    width := if remaining = 0 then 0 else width
    frames := if remaining = 0 then tail else cvqcPrivate1_frame (remaining - 1) width tail }

/-- Resume the parent after a child return. A nonempty sibling queue goes to `enter`. -/
private def cvqcPrivate1_resumeFrameRun (R : cvqcPrivate1_Registers) (remaining width : ℕ) (hCount : remaining < 7)
    (tail : Str) (hFrames : R.frames = cvqcPrivate1_frame remaining width tail)
    (hWidth : R.width = 0) (hScratch : R.scratch = 0) :
    cvqcPrivate1_Run (cfg (.returnCount 0) R.cvqcPrivate1_store)
      (cfg (if remaining = 0 then .returnCount 0 else .enter)
        (cvqcPrivate1_resumedNode R remaining width tail).cvqcPrivate1_store) (remaining + 1 + 2 * (width + 1)) := by
  have h := cvqcPrivate1_frameReturnRun remaining width hCount tail R.cvqcPrivate1_store hFrames
    (by simp [cvqcPrivate1_Registers.cvqcPrivate1_store, hWidth, unary]) (by simp [cvqcPrivate1_Registers.cvqcPrivate1_store, hScratch, unary])
  by_cases hLast : remaining = 0
  · rw [if_pos hLast] at h ⊢
    have hData : Function.update R.cvqcPrivate1_store .frames tail = (cvqcPrivate1_resumedNode R remaining width tail).cvqcPrivate1_store := by
      funext k
      cases k <;> simp [cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_resumedNode, hLast, hWidth]
    rw [hData] at h
    exact h
  · rw [if_neg hLast] at h ⊢
    have hData : cvqcPrivate1_returnedFrameData R.cvqcPrivate1_store (remaining - 1) width tail =
        (cvqcPrivate1_resumedNode R remaining width tail).cvqcPrivate1_store := by
      funext k
      cases k <;> simp [cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_resumedNode, hLast, cvqcPrivate1_returnedFrameData]
    rw [hData] at h
    exact h

private lemma cvqcPrivate1_appendCircuit_store (R : cvqcPrivate1_Registers) (bits : Str) :
    cvqcPrivate1_appendCircuit R.cvqcPrivate1_store bits = ({R with circCode := bits.reverse ++ R.circCode} : cvqcPrivate1_Registers).cvqcPrivate1_store := by
  funext k
  cases k <;> rfl

private lemma cvqcPrivate1_selfDelim_unary (n : ℕ) : selfDelim (unary n) = unary (2 * n) ++ [false] := by
  simp only [selfDelim, unary, List.flatMap_replicate]
  change (List.replicate n (List.replicate 2 true)).flatten ++ [false] = _
  rw [List.flatten_replicate_replicate, Nat.mul_comm]

private def cvqcPrivate1_rootRec (n : ℕ) : cvqcPrivate1_Registers :=
  { width := n, wireCode := (selfDelim (unary ((n - 1) / 3))).reverse,
    circCode := (padEnc (encNat (3 * (n - 1)))).reverse }

private def cvqcPrivate1_initialRun (n : ℕ) : cvqcPrivate1_Run (cvqcPrivate1_initial (unary (n + 1)))
    (cfg .enter (cvqcPrivate1_rootRec (n + 1)).cvqcPrivate1_store) (1 + (n + 1) + (n / 3 + 1) + (n + 1)) := by
  let R₀ : cvqcPrivate1_Registers := { input := unary n, width := 1 }
  let R₁ : cvqcPrivate1_Registers := { width := n + 1, wireFuel := n, headerFuel := n }
  let R₂ : cvqcPrivate1_Registers := { R₁ with wireFuel := 0, wireCode := false :: unary (2 * (n / 3)) }
  have hStart : cvqcPrivate1_Run (cvqcPrivate1_initial (unary (n + 1))) (cfg .countInput R₀.cvqcPrivate1_store) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate1_program .start) none (Function.update (fun _ => []) .input (unary (n + 1)))) = _
    rw [cvqcPrivate1_program, stepAux_onPop]
    simp only [Function.update_self, unary, List.replicate_succ, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> simp [deposit_apply, R₀, cvqcPrivate1_Registers.cvqcPrivate1_store, unary]
  have hScan := cvqcPrivate1_fixedSweep .input [(.width, true), (.headerFuel, true), (.wireFuel, true)]
    .countInput .countWire [] rfl (by simp) R₀.cvqcPrivate1_store n rfl
  have hScanStore : deposit (List.replicate n
      [(.width, true), (.headerFuel, true), (.wireFuel, true)]).flatten
      (Function.update R₀.cvqcPrivate1_store .input []) = R₁.cvqcPrivate1_store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [R₀, R₁, cvqcPrivate1_Registers.cvqcPrivate1_store, unary, List.replicate_succ]
    change List.replicate n true ++ List.replicate 1 true = _
    rw [List.replicate_append_replicate, List.replicate_succ]
  change cvqcPrivate1_Run (cfg .countInput R₀.cvqcPrivate1_store) (cfg .countWire
    (deposit (List.replicate n [(.width, true), (.headerFuel, true), (.wireFuel, true)]).flatten
      (Function.update R₀.cvqcPrivate1_store .input []))) (n + 1) at hScan
  rw [hScanStore] at hScan
  have hWire := cvqcPrivate1_fixedDivide .wireFuel 3 (cvqcPrivate1_trueAt .wireCode 2) .countWire .emitHeader
    [(.wireCode, false)] rfl (by decide) (by decide) R₁.cvqcPrivate1_store n rfl
  have hWireStore : deposit [(.wireCode, false)]
      (deposit (List.replicate (n / 3) (cvqcPrivate1_trueAt .wireCode 2)).flatten
        (Function.update R₁.cvqcPrivate1_store .wireFuel [])) = R₂.cvqcPrivate1_store := by
    funext k
    rw [deposit_apply, deposit_replicate_apply]
    cases k <;> simp [R₁, R₂, cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_trueAt, unary]
    change (List.replicate (n / 3) (List.replicate 2 true)).flatten = _
    rw [List.flatten_replicate_replicate, Nat.mul_comm]
  rw [hWireStore] at hWire
  have hHeader := cvqcPrivate1_fixedSweep .headerFuel (cvqcPrivate1_trueAt .circCode 6) .emitHeader .enter
    (cvqcPrivate1_bitsAt .circCode [true, false]) rfl (by decide) R₂.cvqcPrivate1_store n rfl
  have hHeaderStore : deposit (cvqcPrivate1_bitsAt .circCode [true, false])
      (deposit (List.replicate n (cvqcPrivate1_trueAt .circCode 6)).flatten
        (Function.update R₂.cvqcPrivate1_store .headerFuel [])) = (cvqcPrivate1_rootRec (n + 1)).cvqcPrivate1_store := by
    funext k
    rw [deposit_apply, deposit_replicate_apply]
    cases k <;> simp only [cvqcPrivate1_rootRec, cvqcPrivate1_selfDelim_unary, cvqcPrivate1_padEnc_encNat, List.reverse_append] <;>
      simp [R₁, R₂, cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_trueAt, cvqcPrivate1_bitsAt, unary]
    change (List.replicate n (List.replicate 6 true)).flatten = List.replicate (2 * (3 * n)) true
    rw [List.flatten_replicate_replicate]
    congr 1
    omega
  rw [hHeaderStore] at hHeader
  exact thenRun (thenRun (thenRun hStart hScan) hWire) hHeader

private def cvqcPrivate1_visitedLeaf (R : cvqcPrivate1_Registers) : cvqcPrivate1_Registers := {R with width := 0, offset := R.offset + 1}

private def cvqcPrivate1_leafRun (R : cvqcPrivate1_Registers) (hw : R.width = 1) (hs : R.stride = 0) :
    cvqcPrivate1_Run (cfg .enter R.cvqcPrivate1_store) (cfg (.returnCount 0) (cvqcPrivate1_visitedLeaf R).cvqcPrivate1_store) 2 := by
  let R₁ : cvqcPrivate1_Registers := {R with width := 0}
  have hDivide := cvqcPrivate1_fixedDivide .width 7 [(.stride, true)] .enter .testStride [] rfl
    (by decide) (by decide) R.cvqcPrivate1_store 1 (by simp [cvqcPrivate1_Registers.cvqcPrivate1_store, hw])
  have hS : Function.update R.cvqcPrivate1_store .width [] = R₁.cvqcPrivate1_store := by
    funext k
    cases k <;> rfl
  change cvqcPrivate1_Run (cfg .enter R.cvqcPrivate1_store) (cfg .testStride (Function.update R.cvqcPrivate1_store .width [])) 1 at hDivide
  rw [hS] at hDivide
  have hVisit : cvqcPrivate1_Run (cfg .testStride R₁.cvqcPrivate1_store) (cfg (.returnCount 0) (cvqcPrivate1_visitedLeaf R).cvqcPrivate1_store) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate1_program .testStride) none R₁.cvqcPrivate1_store) = _
    have hl : (R₁.cvqcPrivate1_store .stride).head? = none := by simp [R₁, cvqcPrivate1_Registers.cvqcPrivate1_store, hs, unary]
    simp only [cvqcPrivate1_program, stepAux.eq_2, hl, stepAux.eq_5, Option.isSome_none, stepAux_write, stepAux_jump]
    change some (cfg (Label.returnCount 0) (deposit [(.offset, true)] R₁.cvqcPrivate1_store)) = _
    congr 2
    funext k
    cases k <;> simp [R₁, cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_visitedLeaf, deposit_apply, unary, List.replicate_succ]
  exact thenRun hDivide hVisit

private def cvqcPrivate1_prepNode (R : cvqcPrivate1_Registers) (k : ℕ) : cvqcPrivate1_Registers :=
  { R with width := k, stride := 0, scratch := 0, shift := (k - 1) / 3 }

private def cvqcPrivate1_prepareNodeRun (R : cvqcPrivate1_Registers) (k : ℕ) (hk : 0 < k)
    (hw : R.width = 7 * k) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0) :
    cvqcPrivate1_Run (cfg .enter R.cvqcPrivate1_store) (cfg (.emitGate 0) (cvqcPrivate1_prepNode R k).cvqcPrivate1_store) (4 * (k + 1)) := by
  let R₁ : cvqcPrivate1_Registers := {R with width := 0, stride := k}
  let R₂ : cvqcPrivate1_Registers := {R₁ with width := k, stride := 0, scratch := k}
  let R₃ : cvqcPrivate1_Registers := {R₂ with scratch := k - 1}
  have hDivide := cvqcPrivate1_fixedDivide .width 7 [(.stride, true)] .enter .testStride [] rfl
    (by decide) (by decide) R.cvqcPrivate1_store (7 * k) (by simp [cvqcPrivate1_Registers.cvqcPrivate1_store, hw])
  have hDStore : deposit (List.replicate ((7 * k) / 7) [(.stride, true)]).flatten
      (Function.update R.cvqcPrivate1_store .width []) = R₁.cvqcPrivate1_store := by
    have hMul : (7 * k) / 7 = k := by rw [Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]
    rw [hMul]
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [cvqcPrivate1_Registers.cvqcPrivate1_store, R₁, hst, unary]
  change cvqcPrivate1_Run (cfg .enter R.cvqcPrivate1_store) (cfg .testStride
    (deposit (List.replicate ((7 * k) / 7) [(.stride, true)]).flatten
      (Function.update R.cvqcPrivate1_store .width []))) ((7 * k) / 7 + 1) at hDivide
  rw [hDStore] at hDivide
  have hTest : cvqcPrivate1_Run (cfg .testStride R₁.cvqcPrivate1_store) (cfg .copyStride R₁.cvqcPrivate1_store) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate1_program .testStride) none R₁.cvqcPrivate1_store) = _
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [cvqcPrivate1_program, stepAux, R₁, cvqcPrivate1_Registers.cvqcPrivate1_store, unary, List.replicate_succ, jump, cfg]
  have hCopy := sweepExecution cvqcPrivate1_program .stride (fun _ => [(.width, true), (.scratch, true)])
    .copyStride (onPop .scratch (fun _ => jump .makeShift) (jump .makeShift)) rfl (by decide) R₁.cvqcPrivate1_store
  have hCStore : deposit ((R₁.cvqcPrivate1_store .stride).flatMap (fun _ => [(.width, true), (.scratch, true)]))
      (Function.update R₁.cvqcPrivate1_store .stride []) = R₂.cvqcPrivate1_store := by
    simp only [R₁, cvqcPrivate1_Registers.cvqcPrivate1_store, unary, List.flatMap_replicate]
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [cvqcPrivate1_Registers.cvqcPrivate1_store, R₂, R₁, hsc, unary]
  rw [hCStore, stepAux_onPop] at hCopy
  have hScratch : R₂.cvqcPrivate1_store .scratch = true :: unary (k - 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [cvqcPrivate1_Registers.cvqcPrivate1_store, R₂, unary, List.replicate_succ]
  have hSStore : Function.update R₂.cvqcPrivate1_store .scratch (unary (k - 1)) = R₃.cvqcPrivate1_store := by
    funext s
    cases s <;> rfl
  simp only [hScratch, stepAux_jump] at hCopy
  rw [hSStore] at hCopy
  have hShift := cvqcPrivate1_fixedDivide .scratch 3 [(.shift, true)] .makeShift (.emitGate 0) [] rfl
    (by decide) (by decide) R₃.cvqcPrivate1_store (k - 1) rfl
  have hShStore : deposit (List.replicate ((k - 1) / 3) [(.shift, true)]).flatten
      (Function.update R₃.cvqcPrivate1_store .scratch []) = (cvqcPrivate1_prepNode R k).cvqcPrivate1_store := by
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [cvqcPrivate1_Registers.cvqcPrivate1_store, cvqcPrivate1_prepNode, R₃, R₂, R₁, hsh, unary]
  change cvqcPrivate1_Run (cfg .makeShift R₃.cvqcPrivate1_store) (cfg (.emitGate 0)
    (deposit (List.replicate ((k - 1) / 3) [(.shift, true)]).flatten
      (Function.update R₃.cvqcPrivate1_store .scratch []))) ((k - 1) / 3 + 1) at hShift
  rw [hShStore] at hShift
  have h := thenRun (thenRun (thenRun hDivide hTest) hCopy) hShift
  simp only [R₁, cvqcPrivate1_Registers.cvqcPrivate1_store, unary, List.length_replicate] at h
  exact weaken h (by omega)

private def cvqcPrivate1_treeBudget (v T : ℕ) : ℕ := 1000 * (2 * 7 ^ v - 1) * (T + 1)

private def cvqcPrivate1_treeResult (R : cvqcPrivate1_Registers) (v : ℕ) : cvqcPrivate1_Registers :=
  { R with
    width := 0
    offset := R.offset + 7 ^ v
    circCode := (padEnc (compileBody v R.offset)).reverse ++ R.circCode }

private def cvqcPrivate1_childSeriesBody (v : ℕ) : ℕ → ℕ → Str
  | 0, _ => []
  | r + 1, o => compileBody v o ++ cvqcPrivate1_childSeriesBody v r (o + 7 ^ v)

private lemma cvqcPrivate1_childSeriesBody_ofFn (v r o : ℕ) :
    cvqcPrivate1_childSeriesBody v r o = (List.ofFn fun i : Fin r => compileBody v (o + i.val * 7 ^ v)).flatten := by
  induction r generalizing o with
  | zero => rfl
  | succ r ih =>
    simp only [cvqcPrivate1_childSeriesBody, List.ofFn_succ, List.flatten_cons, ih, Fin.val_zero, zero_mul, add_zero,
      Fin.val_succ, Nat.succ_mul]
    congr 2
    apply congrArg (fun f : Fin r → Str => List.ofFn f)
    funext i
    congr 1
    omega

private def cvqcPrivate1_seriesResult (R : cvqcPrivate1_Registers) (v r : ℕ) (tail : Str) : cvqcPrivate1_Registers :=
  { R with
    width := 0
    offset := R.offset + r * 7 ^ v
    frames := tail
    circCode := (padEnc (cvqcPrivate1_childSeriesBody v r R.offset)).reverse ++ R.circCode }

private def cvqcPrivate1_childSeriesRun (v T : ℕ)
    (runChild : ∀ (R : cvqcPrivate1_Registers), R.width = 7 ^ v → R.stride = 0 → R.scratch = 0 → R.shift = 0 →
      R.offset + 7 ^ v ≤ T → cvqcPrivate1_Run (cfg .enter R.cvqcPrivate1_store)
        (cfg (.returnCount 0) (cvqcPrivate1_treeResult R v).cvqcPrivate1_store) (cvqcPrivate1_treeBudget v T))
    (remaining : ℕ) (R : cvqcPrivate1_Registers) (tail : Str) (hRem : remaining < 7)
    (hw : R.width = 7 ^ v) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0)
    (hf : R.frames = cvqcPrivate1_frame remaining (7 ^ v) tail) (hCap : R.offset + (remaining + 1) * 7 ^ v ≤ T) :
    cvqcPrivate1_Run (cfg .enter R.cvqcPrivate1_store) (cfg (.returnCount 0) (cvqcPrivate1_seriesResult R v (remaining + 1) tail).cvqcPrivate1_store)
      ((remaining + 1) * (cvqcPrivate1_treeBudget v T + 7 + 2 * (7 ^ v + 1))) := by
  have hDest : R.offset + 7 ^ v ≤ T := by
    rw [Nat.succ_mul] at hCap
    omega
  have hRun := runChild R hw hst hsc hsh hDest
  have hNext := cvqcPrivate1_resumeFrameRun (cvqcPrivate1_treeResult R v) remaining (7 ^ v) hRem tail hf rfl hsc
  cases remaining with
  | zero =>
    change cvqcPrivate1_Run (cfg (.returnCount 0) (cvqcPrivate1_treeResult R v).cvqcPrivate1_store)
      (cfg (.returnCount 0) (cvqcPrivate1_resumedNode (cvqcPrivate1_treeResult R v) 0 (7 ^ v) tail).cvqcPrivate1_store) _ at hNext
    have hResult : cvqcPrivate1_resumedNode (cvqcPrivate1_treeResult R v) 0 (7 ^ v) tail = cvqcPrivate1_seriesResult R v 1 tail := by
      simp [cvqcPrivate1_resumedNode, cvqcPrivate1_treeResult, cvqcPrivate1_seriesResult, cvqcPrivate1_childSeriesBody]
    rw [hResult] at hNext
    exact weaken (thenRun hRun hNext) (by omega)
  | succ remaining =>
    let next := cvqcPrivate1_resumedNode (cvqcPrivate1_treeResult R v) (remaining + 1) (7 ^ v) tail
    have hnWidth : next.width = 7 ^ v := by simp [next, cvqcPrivate1_resumedNode]
    have hnFrame : next.frames = cvqcPrivate1_frame remaining (7 ^ v) tail := by simp [next, cvqcPrivate1_resumedNode]
    have hnCap : next.offset + (remaining + 1) * 7 ^ v ≤ T := by
      simp only [next, cvqcPrivate1_resumedNode, cvqcPrivate1_treeResult]
      rw [Nat.succ_mul (remaining + 1)] at hCap
      omega
    change cvqcPrivate1_Run (cfg (.returnCount 0) (cvqcPrivate1_treeResult R v).cvqcPrivate1_store) (cfg .enter next.cvqcPrivate1_store) _ at hNext
    have hTail := cvqcPrivate1_childSeriesRun v T runChild remaining next tail (by omega) hnWidth hst hsc hsh hnFrame hnCap
    have hResult : cvqcPrivate1_seriesResult next v (remaining + 1) tail = cvqcPrivate1_seriesResult R v (remaining + 1 + 1) tail := by
      simp [next, cvqcPrivate1_resumedNode, cvqcPrivate1_treeResult, cvqcPrivate1_seriesResult, cvqcPrivate1_childSeriesBody, Nat.succ_mul, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm, List.reverse_append, cvqcPrivate1_padEnc_append, List.append_assoc]
    rw [hResult] at hTail
    have h := thenRun (thenRun hRun hNext) hTail
    refine weaken h ?_
    rw [Nat.succ_mul (remaining + 1)]
    omega

private lemma cvqcPrivate1_treeBudget_succ (v T : ℕ) :
    cvqcPrivate1_treeBudget (v + 1) T = 7 * cvqcPrivate1_treeBudget v T + 6000 * (T + 1) := by
  unfold cvqcPrivate1_treeBudget
  rw [pow_succ' 7 v]
  have hv : 0 < (7 : ℕ) ^ v := by positivity
  have he : 2 * (7 * 7 ^ v) - 1 = 7 * (2 * 7 ^ v - 1) + 6 := by omega
  rw [he]
  ring

private def cvqcPrivate1_treeRun (v T : ℕ) (R : cvqcPrivate1_Registers)
    (hw : R.width = 7 ^ v) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0)
    (hCap : R.offset + 7 ^ v ≤ T) :
    cvqcPrivate1_Run (cfg .enter R.cvqcPrivate1_store) (cfg (.returnCount 0) (cvqcPrivate1_treeResult R v).cvqcPrivate1_store) (cvqcPrivate1_treeBudget v T) := by
  induction v generalizing R with
  | zero =>
    have h := cvqcPrivate1_leafRun R hw hst
    have he : cvqcPrivate1_visitedLeaf R = cvqcPrivate1_treeResult R 0 := by simp [cvqcPrivate1_visitedLeaf, cvqcPrivate1_treeResult, compileBody, padEnc]
    rw [he] at h
    exact weaken h (by simp [cvqcPrivate1_treeBudget]; omega)
  | succ v ih =>
    let k := (7 : ℕ) ^ v
    let R₁ := cvqcPrivate1_prepNode R k
    let R₂ : cvqcPrivate1_Registers := { R₁ with circCode := (padEnc (cvqcPrivate1_gatesFrom R.offset k ((k - 1) / 3) 0)).reverse ++ R.circCode }
    let R₃ := cvqcPrivate1_pushedNode R₂
    have hk : 0 < k := by dsimp [k]; positivity
    have hw' : R.width = 7 * k := by rw [hw, pow_succ']
    have hEnter := cvqcPrivate1_prepareNodeRun R k hk hw' hst hsc hsh
    have hGates := cvqcPrivate1_gateRoundsRun 0 R₁.cvqcPrivate1_store R.offset k ((k - 1) / 3) rfl rfl rfl rfl
    rw [cvqcPrivate1_appendCircuit_store] at hGates
    change cvqcPrivate1_Run (cfg (.emitGate 0) R₁.cvqcPrivate1_store) (cfg .clearShift R₂.cvqcPrivate1_store)
      (18 * (4 * (R.offset + k + (k - 1) / 3) + 13)) at hGates
    have hFirst := cvqcPrivate1_closeNodeRun R₂ rfl
    have hCap' : R₃.offset + (6 + 1) * 7 ^ v ≤ T := by
      change R.offset + 7 * k ≤ T
      rwa [pow_succ'] at hCap
    have hSeries := cvqcPrivate1_childSeriesRun v T (fun S hw hst hsc hsh hcap => ih S hw hst hsc hsh hcap)
      6 R₃ R.frames (by decide) rfl rfl rfl rfl rfl hCap'
    have hEq : cvqcPrivate1_seriesResult R₃ v (6 + 1) R.frames = cvqcPrivate1_treeResult R (v + 1) := by
      simp [cvqcPrivate1_seriesResult, R₃, cvqcPrivate1_pushedNode, R₂, R₁, cvqcPrivate1_prepNode, cvqcPrivate1_treeResult, cvqcPrivate1_compileBody_cons,
        cvqcPrivate1_childSeriesBody_ofFn, cvqcPrivate1_padEnc_append, List.reverse_append, List.append_assoc,
        k, pow_succ' 7 v, hst, hsc, hsh]
    rw [hEq] at hSeries
    have hCombined := thenRun (thenRun (thenRun hEnter hGates) hFirst) hSeries
    refine weaken hCombined ?_
    rw [cvqcPrivate1_treeBudget_succ]
    change 4 * (k + 1) + 18 * (4 * (R.offset + k + (k - 1) / 3) + 13) +
      (((k - 1) / 3 + 1) + 2 * (k + 1)) +
      (7 * (cvqcPrivate1_treeBudget v T + 7 + 2 * (k + 1))) ≤ 7 * cvqcPrivate1_treeBudget v T + 6000 * (T + 1)
    change R.offset + 7 * k ≤ T at hCap'
    omega

private def cvqcPrivate1_traversedRoot (v : ℕ) : cvqcPrivate1_Registers :=
  { cvqcPrivate1_rootRec (7 ^ v) with
    width := 0
    offset := 7 ^ v
    circCode := (padEnc (compileBody v 0)).reverse ++ (cvqcPrivate1_rootRec (7 ^ v)).circCode }

private lemma cvqcPrivate1_traversedRoot_output (v : ℕ) :
    (cvqcPrivate1_closedFields (cvqcPrivate1_traversedRoot v).cvqcPrivate1_store).stk .output = compileEncoder (unary (7 ^ v)) := by
  rw [cvqcPrivate1_closedFields_output _ rfl]
  simp only [cvqcPrivate1_traversedRoot, cvqcPrivate1_rootRec, cvqcPrivate1_Registers.cvqcPrivate1_store, List.reverse_append, List.reverse_reverse]
  unfold compileEncoder
  rw [show (unary (7 ^ v)).length = 7 ^ v by simp [unary],
    Nat.log_pow (by decide : 1 < (7 : ℕ))]
  change selfDelim (unary ((7 ^ v - 1) / 3)) ++
      (padEnc (encNat (3 * (7 ^ v - 1))) ++ padEnc (compileBody v 0)) ++ [false] =
    selfDelim (unary ((7 ^ v - 1) / 3)) ++
      (selfDelim (encNat (3 * (7 ^ v - 1)) ++ compileBody v 0) ++ [])
  simp [selfDelim, padEnc, List.append_assoc]

private theorem cvqcPrivate1_encoder_polytime_of_traversal
    (hInit : ∀ n : ℕ, 0 < n →
      cvqcPrivate1_Run (cvqcPrivate1_initial (unary n)) (cfg .enter (cvqcPrivate1_rootRec n).cvqcPrivate1_store) (4 * (n + 1)))
    (hTree : ∀ v : ℕ, 1 ≤ v →
      cvqcPrivate1_Run (cfg .enter (cvqcPrivate1_rootRec (7 ^ v)).cvqcPrivate1_store)
        (cfg (.returnCount 0) (cvqcPrivate1_traversedRoot v).cvqcPrivate1_store) (10000 * (7 ^ v + 1) ^ 2)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v →
      f (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  let inp (v : {v : ℕ // 1 ≤ v}) := unary (7 ^ v.val)
  let out (v : {v : ℕ // 1 ≤ v}) := compileEncoder (inp v)
  have hClock : ∀ v : {v : ℕ // 1 ≤ v}, ∃ t ≤ ((inp v).length + 20000) ^ 3,
      ∃ cf : cvqcPrivate1_Config, (flip bind (TM2.step cvqcPrivate1_program))^[t + 1] (some (cvqcPrivate1_initial (inp v))) = some cf ∧
        cf.l = none ∧ cf.stk .output = out v := by
    intro v
    let n := 7 ^ v.val
    let S := (cvqcPrivate1_traversedRoot v.val).cvqcPrivate1_store
    have hn : 0 < n := by dsimp [n]; positivity
    have hStart := hInit n hn
    have hTraverse := hTree v.val v.property
    have hEnd := cvqcPrivate1_finishRootRun S rfl rfl
    have hRun := thenRun (thenRun hStart hTraverse) hEnd
    have hValue : (cvqcPrivate1_closedFields S).stk .output = out v := cvqcPrivate1_traversedRoot_output v.val
    have hSize : (out v).length ≤ 100 * (n + 1) ^ 2 := by
      simpa [out, inp, unary, n] using compileEncoder_length (inp v)
    have hSquare : n + 1 ≤ (n + 1) ^ 2 := by
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n + 1) (Nat.le_add_left 1 n)
    have hBound : 4 * (n + 1) + 10000 * (n + 1) ^ 2 + ((cvqcPrivate1_closedFields S).stk .output).length + 4 ≤
        11000 * (n + 1) ^ 2 := by
      rw [hValue]
      omega
    have hCompare : 11000 * (n + 1) ^ 2 ≤ (n + 20000) ^ 3 := by
      rw [pow_succ' (n + 20000) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hClockTime : 4 * (n + 1) + 10000 * (n + 1) ^ 2 + (((cvqcPrivate1_closedFields S).stk .output).length + 4) ≤
        ((inp v).length + 20000) ^ 3 := by
      change _ ≤ ((unary n).length + 20000) ^ 3
      rw [show (unary n).length = n by simp [unary]]
      exact (by simpa only [Nat.add_assoc] using hBound : _ ≤ 11000 * (n + 1) ^ 2).trans hCompare
    obtain ⟨t, hTime, hEval⟩ := cvqcPrivate1_runClockWitness (weaken hRun hClockTime) rfl rfl
    exact ⟨t, hTime, cvqcPrivate1_closedFields S, hEval, rfl, hValue⟩
  obtain ⟨f, hPoly, hEncode⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate1_program .start 20000 3 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro v
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate1_initial, cfg] using hClock v)
  exact ⟨f, hPoly, fun v hv => (hEncode ⟨v, hv⟩).trans (compileEncoder_correct v)⟩


/-- The explicit concatenated Steane encoder has a polynomial-time classical generator. -/
theorem _root_.QSampVerif.Steane.encoder_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v →
      f (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  apply cvqcPrivate1_encoder_polytime_of_traversal
  · intro n hn
    cases n with
    | zero => omega
    | succ m => exact weaken (cvqcPrivate1_initialRun m) (by omega)
  · intro v _
    let n := 7 ^ v
    let R := cvqcPrivate1_rootRec n
    have h := cvqcPrivate1_treeRun v n R rfl rfl rfl rfl (by simp [R, cvqcPrivate1_rootRec, n])
    have hResult : cvqcPrivate1_treeResult R v = cvqcPrivate1_traversedRoot v := by
      simp [R, n, cvqcPrivate1_treeResult, cvqcPrivate1_traversedRoot, cvqcPrivate1_rootRec]
    rw [hResult] at h
    apply weaken h
    change 1000 * (2 * n - 1) * (n + 1) ≤ 10000 * (n + 1) ^ 2
    calc
      _ ≤ 2000 * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc, ← pow_two]; omega

end QSampVerif.Steane.CompilerMachine

end

section
-- LeanCVQC source module Solutions.Sol_QSampVerif_lemma_3_18


set_option autoImplicit false
open MeasureTheory ProbabilityTheory

private lemma cvqcPrivate2_qs_trunc_step {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (N n : ℕ) (hn : n < N) (B D : ℕ → Ω → ℝ)
    (hB : ∀ k, k ≤ N → StronglyMeasurable[ℱ k] (B k))
    (hD : ∀ k, k ≤ N → StronglyMeasurable[ℱ k] (D k))
    (s v : ℝ) (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → k ≤ N → 0 < c k)
    (hint : ∀ k, 1 ≤ k → k ≤ N →
      Integrable (fun ω => Real.exp (s * (B k ω - B (k - 1) ω) - v * (D k ω - D (k - 1) ω))) P)
    (hinc : ∀ k, 1 ≤ k → k ≤ N →
      P[fun ω => Real.exp (s * (B k ω - B (k - 1) ω) - v * (D k ω - D (k - 1) ω)) | ℱ (k - 1)]
        ≤ᵐ[P] fun _ => c k)
    (hMn_int : Integrable (fun ω =>
      Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i) P) :
    ∀ S : Set Ω, MeasurableSet[ℱ n] S →
      ∫⁻ ω in S, ENNReal.ofReal
        (Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) ∂P ≤
      ENNReal.ofReal (∫ ω in S,
        Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i ∂P) := by
  intro S hS
  let Mn : Ω → ℝ := fun ω => Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i
  let Y : Ω → ℝ := fun ω =>
    Real.exp (s * (B (n + 1) ω - B n ω) - v * (D (n + 1) ω - D n ω))
  have hc_pos : 0 < c (n + 1) := hc (n + 1) (by omega) hn
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 n, c i :=
    Finset.prod_pos fun i hi => hc i (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
  have hMn_nn : ∀ ω, 0 ≤ Mn ω := fun ω => div_nonneg (Real.exp_pos _).le hprod_pos.le
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω => (Real.exp_pos _).le
  have hY_int : Integrable Y P := by
    have h := hint (n + 1) (by omega) hn
    simpa [Y] using h
  have hY_inc : P[Y | ℱ n] ≤ᵐ[P] fun _ => c (n + 1) := by
    have h := hinc (n + 1) (by omega) hn
    simpa [Y] using h
  have hMn_smeas : StronglyMeasurable[ℱ n] Mn := by
    have hB_n : StronglyMeasurable[ℱ n] (B n) := hB n hn.le
    have hD_n : StronglyMeasurable[ℱ n] (D n) := hD n hn.le
    exact (Real.continuous_exp.comp_stronglyMeasurable
      ((hB_n.const_mul s).sub (hD_n.const_mul v))).mul_const _
  have hY_meas : Measurable Y := by
    have hB1 : Measurable (B (n + 1)) := ((hB (n + 1) hn).mono (ℱ.le (n + 1))).measurable
    have hB0 : Measurable (B n) := ((hB n hn.le).mono (ℱ.le n)).measurable
    have hD1 : Measurable (D (n + 1)) := ((hD (n + 1) hn).mono (ℱ.le (n + 1))).measurable
    have hD0 : Measurable (D n) := ((hD n hn.le).mono (ℱ.le n)).measurable
    exact Real.continuous_exp.measurable.comp
      (((hB1.sub hB0).const_mul s).sub ((hD1.sub hD0).const_mul v))
  have h_sup : ∀ K : ℕ,
      ∫⁻ ω in S, ENNReal.ofReal (min (Mn ω) (K : ℝ) * (Y ω / c (n + 1))) ∂P ≤
        ENNReal.ofReal (∫ ω in S, Mn ω ∂P) := by
    intro K
    let W : Ω → ℝ := Set.indicator S (fun ω => min (Mn ω) (K : ℝ))
    have hW_smeas : StronglyMeasurable[ℱ n] W :=
      StronglyMeasurable.indicator
        ((continuous_id.min continuous_const).comp_stronglyMeasurable hMn_smeas) hS
    have hW_nn : ∀ ω, 0 ≤ W ω := fun ω => by
      dsimp [W]
      by_cases hω : ω ∈ S
      · simp [hω, hMn_nn ω, Nat.cast_nonneg]
      · simp [hω]
    have hW_le_K : ∀ ω, ‖W ω‖ ≤ (K : ℝ) := fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn ω)]
      dsimp [W]
      by_cases hω : ω ∈ S
      · simp [hω]
      · simp [hω, Nat.cast_nonneg]
    have hW_int : Integrable W P :=
      Integrable.of_bound (hW_smeas.mono (ℱ.le n)).aestronglyMeasurable (K : ℝ)
        (Filter.Eventually.of_forall hW_le_K)
    have hW_le_ind : ∀ ω, W ω ≤ Set.indicator S Mn ω := fun ω => by
      dsimp [W]
      by_cases hω : ω ∈ S
      · simp [hω]
      · simp [hω]
    have hYc_int : Integrable (fun ω => Y ω / c (n + 1)) P := hY_int.div_const _
    have hWY_int : Integrable (fun ω => W ω * (Y ω / c (n + 1))) P :=
      hYc_int.bdd_mul (hW_smeas.mono (ℱ.le n)).aestronglyMeasurable
        (Filter.Eventually.of_forall hW_le_K)
    have h_boch : ∫ ω, W ω * (Y ω / c (n + 1)) ∂P ≤ ∫ ω in S, Mn ω ∂P := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ n) hW_smeas hWY_int hYc_int
      have hce_div : P[fun ω => Y ω / c (n + 1) | ℱ n] =ᵐ[P]
          fun ω => P[Y | ℱ n] ω / c (n + 1) := by
        have hY_eq : (fun ω => Y ω / c (n + 1)) = (c (n + 1))⁻¹ • Y := by
          ext ω; simp [div_eq_inv_mul]
        rw [hY_eq]
        filter_upwards [condExp_smul (m := ℱ n) (μ := P) (c (n + 1))⁻¹ Y] with ω hω
        simpa [div_eq_inv_mul] using hω
      have hce_le : ∀ᵐ ω ∂P, W ω * (P[fun ω => Y ω / c (n + 1) | ℱ n]) ω ≤ W ω := by
        filter_upwards [hY_inc, hce_div] with ω hω hdiv
        rw [hdiv]
        have h1 : P[Y | ℱ n] ω / c (n + 1) ≤ 1 := (div_le_one hc_pos).mpr hω
        calc W ω * (P[Y | ℱ n] ω / c (n + 1)) ≤ W ω * 1 :=
              mul_le_mul_of_nonneg_left h1 (hW_nn ω)
          _ = W ω := mul_one _
      have hW_ce_int : Integrable (fun ω => W ω * (P[fun ω => Y ω / c (n + 1) | ℱ n]) ω) P :=
        integrable_condExp.congr hpull
      calc ∫ ω, W ω * (Y ω / c (n + 1)) ∂P
          = ∫ ω, P[fun ω => W ω * (Y ω / c (n + 1)) | ℱ n] ω ∂P :=
            (integral_condExp (ℱ.le n)).symm
        _ = ∫ ω, W ω * (P[fun ω => Y ω / c (n + 1) | ℱ n]) ω ∂P :=
            integral_congr_ae hpull
        _ ≤ ∫ ω, W ω ∂P := integral_mono_ae hW_ce_int hW_int hce_le
        _ ≤ ∫ ω, Set.indicator S Mn ω ∂P :=
            integral_mono hW_int (hMn_int.indicator (ℱ.le n S hS)) hW_le_ind
        _ = ∫ ω in S, Mn ω ∂P := integral_indicator (ℱ.le n S hS)
    have hWY_nn : ∀ ω, 0 ≤ W ω * (Y ω / c (n + 1)) := fun ω =>
      mul_nonneg (hW_nn ω) (div_nonneg (hY_nn ω) hc_pos.le)
    have h_lhs_eq : ∫⁻ ω in S, ENNReal.ofReal (min (Mn ω) (K : ℝ) * (Y ω / c (n + 1))) ∂P =
        ENNReal.ofReal (∫ ω, W ω * (Y ω / c (n + 1)) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hWY_int (Filter.Eventually.of_forall hWY_nn)]
      rw [← lintegral_indicator (ℱ.le n S hS)]
      congr 1
      ext ω
      dsimp [W]
      by_cases hω : ω ∈ S
      · simp [hω]
      · simp [hω]
    rw [h_lhs_eq]
    exact ENNReal.ofReal_le_ofReal h_boch
  let g : ℕ → Ω → ENNReal := fun K ω => ENNReal.ofReal (min (Mn ω) (K : ℝ) * (Y ω / c (n + 1)))
  have hg_meas : ∀ K, Measurable (g K) := fun K =>
    (((((hMn_smeas.mono (ℱ.le n)).measurable.min measurable_const).mul
      (hY_meas.div_const _))).ennreal_ofReal)
  have hg_mono : Monotone g := by
    intro K₁ K₂ hK ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (div_nonneg (hY_nn ω) hc_pos.le))
    exact min_le_min_left (Mn ω) (Nat.cast_le.mpr hK)
  have hg_sup : (⨆ K : ℕ, g K) = fun ω =>
      ENNReal.ofReal (Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) := by
    ext ω
    rw [iSup_apply]
    have hprod_succ : ∏ i ∈ Finset.Icc 1 (n + 1), c i = (∏ i ∈ Finset.Icc 1 n, c i) * c (n + 1) := by
      have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i; simp; omega
      rw [h1, Finset.prod_insert (by simp), mul_comm]
    have hM1_eq : Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) /
          ∏ i ∈ Finset.Icc 1 (n + 1), c i = Mn ω * (Y ω / c (n + 1)) := by
      dsimp [Mn, Y]
      rw [hprod_succ, div_mul_div_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hM1_eq]
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (Mn ω)
    refine le_antisymm (iSup_le fun K => ?_) ?_
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (div_nonneg (hY_nn ω) hc_pos.le))
    · have hle := le_iSup (fun K => g K ω) K₀
      have heq : g K₀ ω = ENNReal.ofReal (Mn ω * (Y ω / c (n + 1))) := by
        dsimp [g]
        rw [min_eq_left hK₀]
      rwa [heq] at hle
  calc ∫⁻ ω in S, ENNReal.ofReal
        (Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) ∂P
      = ∫⁻ ω in S, (⨆ K : ℕ, g K ω) ∂P := by
          congr 1; ext ω; have h := (congr_fun hg_sup ω).symm; rwa [iSup_apply] at h
    _ = ⨆ K : ℕ, ∫⁻ ω in S, g K ω ∂P := lintegral_iSup hg_meas hg_mono
    _ ≤ ENNReal.ofReal (∫ ω in S, Mn ω ∂P) := iSup_le h_sup

theorem VerifiedMilestones.lemma_3_18 {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (N : ℕ) (B D : ℕ → Ω → ℝ)
    (hB : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (B n))
    (hD : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (D n))
    (hB0 : B 0 = 0) (hD0 : D 0 = 0) (s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (c : ℕ → ℝ)
    (hc : ∀ n, 1 ≤ n → n ≤ N → 0 < c n)
    (hint : ∀ n, 1 ≤ n → n ≤ N →
      Integrable (fun ω => Real.exp (s * (B n ω - B (n - 1) ω) - v * (D n ω - D (n - 1) ω))) P)
    (hinc : ∀ n, 1 ≤ n → n ≤ N →
      P[fun ω => Real.exp (s * (B n ω - B (n - 1) ω) - v * (D n ω - D (n - 1) ω)) | ℱ (n - 1)]
        ≤ᵐ[P] fun _ => c n) :
    ((∀ n ω, 0 ≤ Real.exp (s * B (min n N) ω - v * D (min n N) ω) /
        ∏ i ∈ Finset.Icc 1 (min n N), c i) ∧
      Supermartingale (fun n ω => Real.exp (s * B (min n N) ω - v * D (min n N) ω) /
        ∏ i ∈ Finset.Icc 1 (min n N), c i) ℱ P) ∧
    ∀ (h : ℝ) (A : Set Ω), MeasurableSet[ℱ N] A → A ⊆ {ω | D N ω ≤ h} →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * B N ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (v * h) * ∏ n ∈ Finset.Icc 1 N, c n) := by
  have _ := hs
  let M : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (s * B (min n N) ω - v * D (min n N) ω) / ∏ i ∈ Finset.Icc 1 (min n N), c i
  have hprod_pos : ∀ k ≤ N, 0 < ∏ i ∈ Finset.Icc 1 k, c i := fun k hk =>
    Finset.prod_pos fun i hi => hc i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hk)
  have hM_nn : ∀ n ω, 0 ≤ M n ω := fun n ω =>
    div_nonneg (Real.exp_pos _).le (hprod_pos (min n N) (min_le_right n N)).le
  have hM_adapted : StronglyAdapted ℱ M := by
    intro n
    have hBn : StronglyMeasurable[ℱ n] (B (min n N)) :=
      (hB (min n N) (min_le_right n N)).mono (ℱ.mono (min_le_left n N))
    have hDn : StronglyMeasurable[ℱ n] (D (min n N)) :=
      (hD (min n N) (min_le_right n N)).mono (ℱ.mono (min_le_left n N))
    exact (Real.continuous_exp.comp_stronglyMeasurable
      ((hBn.const_mul s).sub (hDn.const_mul v))).mul_const _
  have hM_unstop_int : ∀ n ≤ N, Integrable (fun ω =>
      Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i) P := by
    intro n hn
    induction n with
    | zero =>
      simp [hB0, hD0]
    | succ n ih =>
      have hn' : n < N := hn
      have hMn := ih hn'.le
      have htrunc := cvqcPrivate2_qs_trunc_step P ℱ N n hn' B D hB hD s v c hc hint hinc hMn Set.univ
        MeasurableSet.univ
      have hMn1_smeas : StronglyMeasurable (fun ω =>
          Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) := by
        have hB1 : StronglyMeasurable (B (n + 1)) := (hB (n + 1) hn).mono (ℱ.le (n + 1))
        have hD1 : StronglyMeasurable (D (n + 1)) := (hD (n + 1) hn).mono (ℱ.le (n + 1))
        exact (Real.continuous_exp.comp_stronglyMeasurable
          ((hB1.const_mul s).sub (hD1.const_mul v))).mul_const _
      refine ⟨hMn1_smeas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω =>
        div_nonneg (Real.exp_pos _).le (hprod_pos (n + 1) hn).le)]
      have hlt : ∫⁻ ω in Set.univ, ENNReal.ofReal
            (Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) ∂P < ⊤ :=
        htrunc.trans_lt ENNReal.ofReal_lt_top
      simpa using hlt
  have hM_int : ∀ n, Integrable (M n) P := fun n => by
    simpa [M] using hM_unstop_int (min n N) (min_le_right n N)
  have hM_step : ∀ n, P[M (n + 1) | ℱ n] ≤ᵐ[P] M n := by
    intro n
    by_cases hn : n < N
    · have hS_le : ∀ S : Set Ω, MeasurableSet[ℱ n] S →
          ∫ ω in S, M (n + 1) ω ∂P ≤ ∫ ω in S, M n ω ∂P := by
        intro S hS
        have htrunc := cvqcPrivate2_qs_trunc_step P ℱ N n hn B D hB hD s v c hc hint hinc
          (hM_unstop_int n hn.le) S hS
        have hMn1_eq : ∀ ω, M (n + 1) ω =
            Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i := fun ω => by
          simp [M, Nat.min_eq_left (Nat.succ_le_of_lt hn)]
        have hMn_eq : ∀ ω, M n ω =
            Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i := fun ω => by
          simp [M, Nat.min_eq_left hn.le]
        simp_rw [← hMn1_eq, ← hMn_eq] at htrunc
        have h_ofReal : ENNReal.ofReal (∫ ω in S, M (n + 1) ω ∂P) =
            ∫⁻ ω in S, ENNReal.ofReal (M (n + 1) ω) ∂P :=
          ofReal_integral_eq_lintegral_ofReal (hM_int (n + 1)).integrableOn
            (Filter.Eventually.of_forall fun ω => hM_nn (n + 1) ω)
        rw [← h_ofReal] at htrunc
        exact (ENNReal.ofReal_le_ofReal_iff
          (setIntegral_nonneg (ℱ.le n S hS) fun ω _ => hM_nn n ω)).mp htrunc
      let g : Ω → ℝ := fun ω => P[M (n + 1) | ℱ n] ω - M n ω
      have hg_smeas : StronglyMeasurable[ℱ n] g :=
        stronglyMeasurable_condExp.sub (hM_adapted n)
      have hg_int : Integrable g P := integrable_condExp.sub (hM_int n)
      let S : Set Ω := {ω | 0 < g ω}
      have hS_meas : MeasurableSet[ℱ n] S :=
        (@stronglyMeasurable_const _ _ (ℱ n) _ _).measurableSet_lt hg_smeas
      have hS_int_le : ∫ ω in S, g ω ∂P ≤ 0 := by
        have hce := setIntegral_condExp (ℱ.le n) (hM_int (n + 1)) hS_meas
        have hsub : ∫ ω in S, g ω ∂P = ∫ ω in S, P[M (n + 1) | ℱ n] ω ∂P - ∫ ω in S, M n ω ∂P :=
          integral_sub integrable_condExp.integrableOn (hM_int n).integrableOn
        rw [hsub, hce]
        linarith [hS_le S hS_meas]
      have hS_ind_le : ∫ ω, Set.indicator S g ω ∂P ≤ 0 := by
        rwa [integral_indicator (ℱ.le n S hS_meas)]
      have hS_ind_nn : ∀ ω, 0 ≤ Set.indicator S g ω := fun ω => by
        by_cases hω : ω ∈ S
        · simp [hω, hω.out.le]
        · simp [hω]
      have hS_ind_int : Integrable (Set.indicator S g) P := hg_int.indicator (ℱ.le n S hS_meas)
      have hS_ae0 : Set.indicator S g =ᵐ[P] 0 := by
        have heq0 : ∫ ω, Set.indicator S g ω ∂P = 0 :=
          le_antisymm hS_ind_le (integral_nonneg hS_ind_nn)
        exact (integral_eq_zero_iff_of_nonneg hS_ind_nn hS_ind_int).mp heq0
      filter_upwards [hS_ae0] with ω hω
      by_contra hgt
      have hlt : 0 < g ω := sub_pos.mpr (lt_of_not_ge hgt)
      have hmem : ω ∈ S := hlt
      simp only [Pi.zero_apply, Set.indicator_of_mem hmem] at hω
      exact hlt.ne' hω
    · have hN_le : N ≤ n := le_of_not_gt hn
      have hMeq : M (n + 1) = M n := by
        ext ω
        simp [M, Nat.min_eq_right hN_le, Nat.min_eq_right (hN_le.trans (Nat.le_succ n))]
      rw [hMeq, condExp_of_stronglyMeasurable (ℱ.le n) (hM_adapted n) (hM_int n)]
  have hM_super : Supermartingale M ℱ P := supermartingale_nat hM_adapted hM_int hM_step
  refine ⟨⟨hM_nn, hM_super⟩, ?_⟩
  intro h A hA hAD
  have hM_exp : ∫ ω, M N ω ∂P ≤ 1 := by
    have h0N := hM_super.setIntegral_le (Nat.zero_le N) MeasurableSet.univ
    have hM0 : M 0 = fun _ => 1 := by ext ω; simp [M, hB0, hD0]
    simp only [Measure.restrict_univ] at h0N
    simpa [hM0] using h0N
  have hprodN_pos : 0 < ∏ i ∈ Finset.Icc 1 N, c i := hprod_pos N le_rfl
  let K : ℝ := Real.exp (v * h) * ∏ n ∈ Finset.Icc 1 N, c n
  have hK_nn : 0 ≤ K := mul_nonneg (Real.exp_pos _).le hprodN_pos.le
  have hpt : ∀ ω ∈ A, ENNReal.ofReal (Real.exp (s * B N ω)) ≤ ENNReal.ofReal K * ENNReal.ofReal (M N ω) := by
    intro ω hω
    rw [← ENNReal.ofReal_mul hK_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hDle : D N ω ≤ h := hAD hω
    have hvle : v * D N ω ≤ v * h := mul_le_mul_of_nonneg_left hDle hv
    have hMN_eq : K * M N ω = Real.exp (s * B N ω + v * (h - D N ω)) := by
      dsimp [K, M]
      rw [min_self]
      calc (Real.exp (v * h) * ∏ n ∈ Finset.Icc 1 N, c n) *
            (Real.exp (s * B N ω - v * D N ω) / ∏ i ∈ Finset.Icc 1 N, c i)
          = (Real.exp (v * h) * Real.exp (s * B N ω - v * D N ω)) *
              ((∏ i ∈ Finset.Icc 1 N, c i) / (∏ i ∈ Finset.Icc 1 N, c i)) := by ring
        _ = Real.exp (v * h) * Real.exp (s * B N ω - v * D N ω) := by
              rw [div_self hprodN_pos.ne', mul_one]
        _ = Real.exp (s * B N ω + v * (h - D N ω)) := by
              rw [← Real.exp_add]; congr 1; ring
    rw [hMN_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * B N ω)) ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal K * ENNReal.ofReal (M N ω) ∂P :=
        lintegral_mono_ae (ae_restrict_of_forall_mem (ℱ.le N A hA) hpt)
    _ = ENNReal.ofReal K * ∫⁻ ω in A, ENNReal.ofReal (M N ω) ∂P :=
        lintegral_const_mul _ (((hM_adapted N).mono (ℱ.le N)).measurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (M N ω) ∂P :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
    _ = ENNReal.ofReal K * ENNReal.ofReal (∫ ω, M N ω ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hM_int N) (Filter.Eventually.of_forall (hM_nn N))]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal 1 :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hM_exp) zero_le
    _ = ENNReal.ofReal K := by simp

end

section
-- LeanCVQC source module Solutions.Sol_QSampVerif_lemma_13_10



set_option autoImplicit false

namespace QSampVerif







end QSampVerif

open QSampVerif

theorem VerifiedMilestones.lemma_13_10 {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℂ ι) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) :
    Matrix.vecMulVec (WithLp.ofLp a) (star (WithLp.ofLp b)) =
      ∑ k : Fin 4, zPhase k • Matrix.vecMulVec (WithLp.ofLp ((2⁻¹ : ℂ) • (a + zPhase k • b)))
        (star (WithLp.ofLp ((2⁻¹ : ℂ) • (a + zPhase k • b)))) ∧
    ∀ k : Fin 4, ‖(2⁻¹ : ℂ) • (a + zPhase k • b)‖ ≤ 1  := QSampVerif.vector_polarization a b ha hb

end

section
-- LeanCVQC source module Solutions.Sol_QSampVerif_lemma_13_11


set_option autoImplicit false

namespace QSampVerif
open scoped Matrix











end QSampVerif


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix ComplexOrder




end QSampVerif

open QSampVerif
open scoped Matrix
open scoped ComplexOrder

theorem VerifiedMilestones.lemma_13_11 {ι κ : Type*} [Fintype ι] [Fintype κ] (Ω : Matrix ι ι ℂ) (hΩ : Ω.PosSemidef)
    (Ai Aj : Matrix κ ι ℂ) (hi : 0 < refMass Ω Ai) (hj : 0 < refMass Ω Aj)
    (X : Matrix ι ι ℂ) :
    Ai * X * Ajᴴ = ∑ k : Fin 4, zPhase k •
      (((2⁻¹ : ℂ) • ((((refMass Ω Aj / refMass Ω Ai) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • Ai +
          zPhase k • ((((refMass Ω Aj / refMass Ω Ai) ^ (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ) • Aj)) * X *
        ((2⁻¹ : ℂ) • ((((refMass Ω Aj / refMass Ω Ai) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • Ai +
          zPhase k • ((((refMass Ω Aj / refMass Ω Ai) ^ (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ) • Aj))ᴴ) ∧
    ∑ k : Fin 4, refMass Ω
      ((2⁻¹ : ℂ) • ((((refMass Ω Aj / refMass Ω Ai) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • Ai +
          zPhase k • ((((refMass Ω Aj / refMass Ω Ai) ^ (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ) • Aj)) =
      2 * Real.sqrt (refMass Ω Ai * refMass Ω Aj)  := QSampVerif.balanced_operator_polarization Ω hΩ Ai Aj hi hj X

end

section
-- LeanCVQC source module Solutions.Sol_QSampVerif_lemma_3_16


set_option autoImplicit false

open QSampVerif
open scoped BigOperators

-- A boundary edge either disagrees outside S or contributes to a degree in S.
private theorem cvqcPrivate5_singleton_boundary_le {V : Type*} [DecidableEq V]
    (S : Finset V) (s : V → Bool) (b : Bool) (A : Finset V)
    (hA : ∀ v, v ∈ A ↔ v ∉ S ∧ s v = b) (e : Sym2 V) :
    (⟨{e}⟩ : Multigraph V).boundary A ≤ (⟨{e}⟩ : Multigraph V).disagreements S s +
      ∑ v ∈ S, (⟨{e}⟩ : Multigraph V).degree v := by
  refine e.inductionOn fun u w => ?_
  by_cases hIncident : ∃ v ∈ S, v ∈ s(u, w)
  · obtain ⟨v, hv, hEdge⟩ := hIncident
    have hDegree : 1 ≤ (⟨{s(u, w)}⟩ : Multigraph V).degree v := by
      by_cases he : s(u, w) = s(v, v) <;> simp [Multigraph.degree, he, hEdge]
    have hDegreeSum := hDegree.trans (Finset.single_le_sum
      (fun t _ => Nat.zero_le ((⟨{s(u, w)}⟩ : Multigraph V).degree t)) hv)
    have hCut : (⟨{s(u, w)}⟩ : Multigraph V).boundary A ≤ 1 :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_singleton _)
    omega
  have hu : u ∉ S := fun hu => hIncident ⟨u, hu, Sym2.mem_mk_left u w⟩
  have hw : w ∉ S := fun hw => hIncident ⟨w, hw, Sym2.mem_mk_right u w⟩
  have hc (v : V) (hv : v ∉ S) : decide (v ∈ A) = decide (s v = b) := by
    simp [hA v, hv]
  have hCross : Multigraph.crosses A s(u, w) = (s u != s w) := by
    change (decide (u ∈ A) ^^ decide (w ∈ A)) = (s u != s w)
    rw [hc u hu, hc w hw]
    cases b <;> cases s u <;> cases s w <;> decide
  have hEq : (⟨{s(u, w)}⟩ : Multigraph V).boundary A =
      (⟨{s(u, w)}⟩ : Multigraph V).disagreements S s := by
    unfold Multigraph.boundary Multigraph.disagreements
    rw [Multiset.filter_singleton, Multiset.filter_singleton]
    simp [hCross, hu, hw]
  omega

private theorem cvqcPrivate5_boundary_le_disagreements {V : Type*} [DecidableEq V]
    (G : Multigraph V) (S : Finset V) (s : V → Bool) (b : Bool) (A : Finset V)
    (hA : ∀ v, v ∈ A ↔ v ∉ S ∧ s v = b) :
    G.boundary A ≤ G.disagreements S s + ∑ v ∈ S, G.degree v := by
  -- Add the single-edge bounds over the edge multiset to retain multiplicity.
  rcases G with ⟨edges⟩
  induction edges using Multiset.induction_on with
  | empty => simp [Multigraph.boundary, Multigraph.disagreements, Multigraph.degree]
  | cons e edges ih =>
    have he := cvqcPrivate5_singleton_boundary_le S s b A hA e
    simp only [Multigraph.boundary, Multigraph.disagreements, Multigraph.degree] at ih he ⊢
    rw [← Multiset.singleton_add]
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.map_add, Multiset.sum_add,
      Finset.sum_add_distrib]
    omega

theorem VerifiedMilestones.lemma_3_16 {V : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V) (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (α : ℝ) (_hα : 0 ≤ α) (hG : G.HasEdgeExpansion α)
    (S : Finset V) (s : V → Bool) :
    α * (min (Finset.univ.filter fun v => v ∉ S ∧ s v = false).card
        (Finset.univ.filter fun v => v ∉ S ∧ s v = true).card : ℕ) - (Δ : ℝ) * S.card ≤
      (G.disagreements S s : ℝ) := by
  let A (b : Bool) : Finset V := Finset.univ.filter fun v => v ∉ S ∧ s v = b
  change α * (min (A false).card (A true).card : ℕ) - (Δ : ℝ) * S.card ≤ _
  have hA (b : Bool) (v : V) : v ∈ A b ↔ v ∉ S ∧ s v = b := by simp [A]
  have hDisjoint : Disjoint (A false) (A true) := by
    refine Finset.disjoint_left.mpr fun v hv₀ hv₁ => ?_
    exact Bool.false_ne_true (((hA false v).mp hv₀).2.symm.trans ((hA true v).mp hv₁).2)
  have hCard := Finset.card_le_univ (A false ∪ A true)
  rw [Finset.card_union_of_disjoint hDisjoint] at hCard
  have hDegree : ∑ v ∈ S, G.degree v ≤ Δ * S.card := by
    calc
      ∑ v ∈ S, G.degree v ≤ ∑ _v ∈ S, Δ := Finset.sum_le_sum fun v _ => hΔ v
      _ = Δ * S.card := by simp [Nat.mul_comm]
  have bound (b : Bool) (hb : 2 * (A b).card ≤ Fintype.card V) :
      α * (A b).card - (Δ : ℝ) * S.card ≤ G.disagreements S s := by
    have hb' : (2 : ℝ) * ((A b).card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hb
    have hExp := hG (A b) (by linarith)
    have hCount := (cvqcPrivate5_boundary_le_disagreements G S s b (A b) (hA b)).trans
      (Nat.add_le_add_left hDegree _)
    have hCount' : (G.boundary (A b) : ℝ) ≤ (G.disagreements S s : ℝ) + (Δ : ℝ) * S.card := by
      exact_mod_cast hCount
    linarith
  rcases le_total (A false).card (A true).card with h | h
  · rw [min_eq_left h]
    exact bound false (by omega)
  · rw [min_eq_right h]
    exact bound true (by omega)

end

section
-- LeanCVQC source module Solutions.Sol_QSampVerif_lemma_3_15


set_option autoImplicit false

namespace QSampVerif
namespace Multigraph

variable {V : Type*} (G : Multigraph V)

private def cvqcPrivate6_edgeEnergy (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (f u - f v) ^ 2, fun u v => by ring⟩

/-- Sum of the squared endpoint differences, counted once per edge with multiplicity.
A loop contributes zero. -/
private noncomputable def cvqcPrivate6_dirichletEnergy (f : V → ℝ) : ℝ :=
  (G.edges.map (cvqcPrivate6_edgeEnergy f)).sum

variable [DecidableEq V]

private def cvqcPrivate6_indicator (A : Finset V) (v : V) : ℝ := if v ∈ A then 1 else 0

/-- Centering the indicator leaves each edge difference unchanged. Crossing edges contribute
one to the energy and all other edges contribute zero. -/
private theorem cvqcPrivate6_dirichletEnergy_indicator_sub_const (A : Finset V) (c : ℝ) :
    G.cvqcPrivate6_dirichletEnergy (fun v => cvqcPrivate6_indicator A v - c) = (G.boundary A : ℝ) := by
  have hEdge (e : Sym2 V) :
      cvqcPrivate6_edgeEnergy (fun v => cvqcPrivate6_indicator A v - c) e = if crosses A e then 1 else 0 := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
        simp [cvqcPrivate6_edgeEnergy, crosses, cvqcPrivate6_indicator, hu, hv]
  unfold cvqcPrivate6_dirichletEnergy boundary
  simp_rw [hEdge]
  induction G.edges using Multiset.induction_on with
  | empty => simp
  | cons e edges ih =>
    by_cases h : crosses A e = true <;> simp [h, ih, add_comm]

/-- An energy lower bound on zero-mean functions implies edge expansion with half the
same constant, by applying it to the centered indicator of a set of at most half the vertices.
This is the cut estimate used in the proof of Lemma 3.15. -/
private theorem cvqcPrivate6_hasEdgeExpansion_of_poincare [Fintype V] {γ : ℝ} (hγ : 0 ≤ γ)
    (hGap : ∀ f : V → ℝ, ∑ v, f v = 0 → γ * (∑ v, f v ^ 2) ≤ G.cvqcPrivate6_dirichletEnergy f) :
    G.HasEdgeExpansion (γ / 2) := by
  intro A hA
  by_cases hEmpty : A = ∅
  · subst A
    simp
  have hApos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
  have hN : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast hApos.trans_le A.card_le_univ
  let p : ℝ := A.card / (Fintype.card V : ℝ)
  let f : V → ℝ := fun v => cvqcPrivate6_indicator A v - p
  have hp : (Fintype.card V : ℝ) * p = A.card := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hN.ne'
  have hpHalf : p ≤ 1 / 2 := by
    apply (div_le_iff₀ hN).mpr
    linarith
  have hIndicator : ∑ v, cvqcPrivate6_indicator A v = (A.card : ℝ) := by
    simp [cvqcPrivate6_indicator, Finset.sum_ite_mem]
  have hfZero : ∑ v, f v = 0 := by
    simp [f, Finset.sum_sub_distrib, hIndicator, nsmul_eq_mul, hp]
  have hfSq : (∑ v, f v ^ 2) = (A.card : ℝ) * (1 - p) := by
    have hSq (v : V) : f v ^ 2 = (1 - 2 * p) * cvqcPrivate6_indicator A v + p * p := by
      by_cases hv : v ∈ A <;> simp [f, cvqcPrivate6_indicator, hv] <;> ring
    simp_rw [hSq, Finset.sum_add_distrib, ← Finset.mul_sum, hIndicator,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hp]
    ring
  have hVariance : (A.card : ℝ) / 2 ≤ ∑ v, f v ^ 2 := by
    rw [hfSq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hBound := (mul_le_mul_of_nonneg_left hVariance hγ).trans (hGap f hfZero)
  change γ * ((A.card : ℝ) / 2) ≤ G.cvqcPrivate6_dirichletEnergy (fun v => cvqcPrivate6_indicator A v - p) at hBound
  rw [show γ * ((A.card : ℝ) / 2) = γ / 2 * A.card by ring,
    cvqcPrivate6_dirichletEnergy_indicator_sub_const] at hBound
  exact hBound

end Multigraph

private def cvqcPrivate6_shearX {r : ℕ} (c : ZMod r) : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun z := (z.1 + (2 * z.2 + c), z.2)
  invFun z := (z.1 - (2 * z.2 + c), z.2)
  left_inv z := by simp
  right_inv z := by simp

private def cvqcPrivate6_shearY {r : ℕ} (c : ZMod r) : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun z := (z.1, z.2 + (2 * z.1 + c))
  invFun z := (z.1, z.2 - (2 * z.1 + c))
  left_inv z := by simp
  right_inv z := by simp

private theorem cvqcPrivate6_mggGraph_dirichletEnergy (r : ℕ) [NeZero r] (f : ZMod r × ZMod r → ℝ) :
    (mggGraph r).cvqcPrivate6_dirichletEnergy f = 8 * (∑ z, f z ^ 2) - 2 * (∑ z, f z *
      (f (z.1 + 2 * z.2, z.2) + f (z.1 + (2 * z.2 + 1), z.2) +
        f (z.1, z.2 + 2 * z.1) + f (z.1, z.2 + (2 * z.1 + 1)))) := by
  have hExpand (z : ZMod r × ZMod r) :
      (f z - f (cvqcPrivate6_shearX 0 z)) ^ 2 + ((f z - f (cvqcPrivate6_shearX 1 z)) ^ 2 +
        ((f z - f (cvqcPrivate6_shearY 0 z)) ^ 2 + (f z - f (cvqcPrivate6_shearY 1 z)) ^ 2)) =
      4 * f z ^ 2 + (f (cvqcPrivate6_shearX 0 z) ^ 2 + f (cvqcPrivate6_shearX 1 z) ^ 2 +
        f (cvqcPrivate6_shearY 0 z) ^ 2 + f (cvqcPrivate6_shearY 1 z) ^ 2) -
      2 * (f z * (f (cvqcPrivate6_shearX 0 z) + f (cvqcPrivate6_shearX 1 z) + f (cvqcPrivate6_shearY 0 z) + f (cvqcPrivate6_shearY 1 z))) := by
    ring
  have hPerm (e : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r)) :
      (∑ z, f (e z) ^ 2) = ∑ z, f z ^ 2 := e.sum_comp fun z => f z ^ 2
  simp only [Multigraph.cvqcPrivate6_dirichletEnergy, mggGraph, Multiset.map_bind, Multiset.sum_bind,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Multigraph.cvqcPrivate6_edgeEnergy, Sym2.lift_mk]
  simp only [show ∀ z : ZMod r × ZMod r, (z.1 + 2 * z.2, z.2) = cvqcPrivate6_shearX 0 z by
      intro z; simp [cvqcPrivate6_shearX],
    show ∀ z : ZMod r × ZMod r, (z.1 + (2 * z.2 + 1), z.2) = cvqcPrivate6_shearX 1 z by
      intro z; rfl,
    show ∀ z : ZMod r × ZMod r, (z.1, z.2 + 2 * z.1) = cvqcPrivate6_shearY 0 z by
      intro z; simp [cvqcPrivate6_shearY],
    show ∀ z : ZMod r × ZMod r, (z.1, z.2 + (2 * z.1 + 1)) = cvqcPrivate6_shearY 1 z by
      intro z; rfl]
  change (∑ z : ZMod r × ZMod r,
    ((f z - f (cvqcPrivate6_shearX 0 z)) ^ 2 + ((f z - f (cvqcPrivate6_shearX 1 z)) ^ 2 +
      ((f z - f (cvqcPrivate6_shearY 0 z)) ^ 2 + (f z - f (cvqcPrivate6_shearY 1 z)) ^ 2)))) = _
  simp_rw [hExpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hPerm]
  ring

end QSampVerif

open QSampVerif

theorem VerifiedMilestones.lemma_3_15 (r : ℕ) [NeZero r] (A : Finset (ZMod r × ZMod r))
    (hA : (A.card : ℝ) ≤ (r : ℝ) ^ 2 / 2) :
    (8 - 5 * Real.sqrt 2) / 2 * (A.card : ℝ) ≤ ((mggGraph r).boundary A : ℝ) := by
  have hSqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hγ : 0 ≤ 8 - 5 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hGap (f : ZMod r × ZMod r → ℝ) (hf : ∑ v, f v = 0) :
      (8 - 5 * Real.sqrt 2) * (∑ v, f v ^ 2) ≤ (mggGraph r).cvqcPrivate6_dirichletEnergy f := by
    rw [cvqcPrivate6_mggGraph_dirichletEnergy]
    have hQuad := (abs_le.mp (DetANN.mgg_quadratic_form_bound r f hf)).2
    linarith only [hQuad]
  apply (mggGraph r).cvqcPrivate6_hasEdgeExpansion_of_poincare hγ hGap A
  simpa [Fintype.card_prod, ZMod.card, pow_two] using hA

end


