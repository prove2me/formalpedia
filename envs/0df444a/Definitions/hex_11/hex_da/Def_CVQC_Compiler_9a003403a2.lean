-- Prove2me | Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
-- name    : CVQC_Compiler_9a003403a2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T17:27:02.255859+00:00
-- url     : https://prove2.me/theorems/11da0d9d-d900-528a-8300-622ed6805428
-- title:
--   Dyadic root computation and bounded-stack native execution
-- statement:
--   - **Dyadic Root Machine.** The comparator and stack arithmetic interpret their little-endian inputs identically.
--   - **Real Compiler Layout.** The comparator, two logical wires, and the zero and borrowed gate wires.
--   - **Real Compiler Placement.** Keep the data wires first, then the shared phase wire, then the common clean workspace.
--   - **Real Compiler Readout.** Extend an original data and phase assignment by zeros on every workspace wire.
--
--   The corresponding formal source files are [Lem_QSampVerif_DyadicRootMachine](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DyadicRootMachine.lean), [Lem_QSampVerif_RealCompilerLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCompilerLayout.lean), [Lem_QSampVerif_RealCompilerPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCompilerPlacement.lean), [Lem_QSampVerif_RealCompilerReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCompilerReadout.lean), [Lem_QSampVerif_BoundedStackNativeStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackNativeStep.lean), [Lem_QSampVerif_BoundedStackNativeIteration](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackNativeIteration.lean), [Lem_QSampVerif_BoundedStackPaddedIO](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackPaddedIO.lean), [Lem_QSampVerif_BoundedStackPaddedCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackPaddedCircuit.lean), [Lem_QSampVerif_BoundedStackPaddedRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackPaddedRound.lean), [Lem_QSampVerif_NativeBoundedStackBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeBoundedStackBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DyadicRootMachine.lean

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

import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DyadicRootMachine


set_option autoImplicit false

namespace QSampVerif.DyadicTickets

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2

private structure cvqcPrivate1_Words where
  root : List Bool
  remainder : List Bool
  digits : List Bool

private def cvqcPrivate1_firstWords : cvqcPrivate1_Words := ⟨[true, false], [true, false], [true]⟩

private def cvqcPrivate1_Words.cvqcPrivate1_step (s : cvqcPrivate1_Words) : cvqcPrivate1_Words :=
  let (d, b) := subtract s.remainder s.root true
  ⟨(!b) :: (s.root ++ [false]), (!b) :: (!b) :: (if b then s.remainder else d), (!b) :: s.digits⟩

private def cvqcPrivate1_Words.cvqcPrivate1_numeric (s : cvqcPrivate1_Words) : RootState := ⟨value s.root, value s.remainder⟩

private theorem cvqcPrivate1_value_append_zero (xs : List Bool) : value (xs ++ [false]) = value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [value, ih]

private theorem cvqcPrivate1_Words.cvqcPrivate1_step_numeric (s : cvqcPrivate1_Words) (h : s.remainder.length = s.root.length) :
    s.cvqcPrivate1_step.cvqcPrivate1_numeric = s.cvqcPrivate1_numeric.step := by
  have hBorrow := subtract_noBorrow_iff h true
  have hNoBorrow : (subtract s.remainder s.root true).2 = false ↔
      value s.root < value s.remainder := by
    simpa [Nat.succ_le_iff, Bool.toNat] using hBorrow
  cases hb : (subtract s.remainder s.root true).2 with
  | false =>
    have hlo := hNoBorrow.mp hb
    have hVal := subtract_value_of_noBorrow h true hb
    simp [cvqcPrivate1_Words.cvqcPrivate1_step, cvqcPrivate1_Words.cvqcPrivate1_numeric, RootState.step, hb, hlo, value, hVal, cvqcPrivate1_value_append_zero]
    omega
  | true =>
    have hNo : ¬ value s.root < value s.remainder := fun h => by
      have := hNoBorrow.mpr h
      simp_all
    simp [cvqcPrivate1_Words.cvqcPrivate1_step, cvqcPrivate1_Words.cvqcPrivate1_numeric, RootState.step, hb, hNo, value, cvqcPrivate1_value_append_zero]
    omega

private theorem cvqcPrivate1_Words.cvqcPrivate1_step_width (s : cvqcPrivate1_Words) (h : s.remainder.length = s.root.length) :
    s.cvqcPrivate1_step.root.length = s.root.length + 2 ∧
      s.cvqcPrivate1_step.remainder.length = s.root.length + 2 ∧
      s.cvqcPrivate1_step.digits.length = s.digits.length + 1 := by
  have hDiff := subtract_length h true
  cases hb : (subtract s.remainder s.root true).2 <;>
    simp [cvqcPrivate1_Words.cvqcPrivate1_step, hb, hDiff, h, Nat.add_assoc]

private theorem cvqcPrivate1_Words.cvqcPrivate1_step_digits (s : cvqcPrivate1_Words) (h : value s.digits = value s.root) :
    value s.cvqcPrivate1_step.digits = value s.cvqcPrivate1_step.root := by
  simp [cvqcPrivate1_Words.cvqcPrivate1_step, value, cvqcPrivate1_value_append_zero, h]

private def cvqcPrivate1_afterWords (n : ℕ) := (cvqcPrivate1_Words.cvqcPrivate1_step^[n]) cvqcPrivate1_firstWords

private theorem cvqcPrivate1_afterWords_invariant (n : ℕ) :
    (cvqcPrivate1_afterWords n).cvqcPrivate1_numeric = rootPrefix n ∧
      (cvqcPrivate1_afterWords n).remainder.length = (cvqcPrivate1_afterWords n).root.length ∧
      (cvqcPrivate1_afterWords n).digits.length = n + 1 ∧
      value (cvqcPrivate1_afterWords n).digits = (cvqcPrivate1_afterWords n).cvqcPrivate1_numeric.root := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hValue, hWidth, hDigits, hDigitsValue⟩ := ih
    have hStep : cvqcPrivate1_afterWords (n + 1) = (cvqcPrivate1_afterWords n).cvqcPrivate1_step := Function.iterate_succ_apply' ..
    have hNext := (cvqcPrivate1_afterWords n).cvqcPrivate1_step_width hWidth
    rw [hStep, rootPrefix, (cvqcPrivate1_afterWords n).cvqcPrivate1_step_numeric hWidth, hValue]
    exact ⟨rfl, hNext.2.1.trans hNext.1.symm, hNext.2.2.trans (by omega),
      by
        rw [← hValue, ← (cvqcPrivate1_afterWords n).cvqcPrivate1_step_numeric hWidth]
        exact (cvqcPrivate1_afterWords n).cvqcPrivate1_step_digits hDigitsValue⟩

/-- The comparator and stack arithmetic interpret their little-endian inputs identically. -/
theorem thresholdNumber_eq_value (xs : List Bool) : thresholdNumber xs = value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [thresholdNumber, value, ih]

private theorem cvqcPrivate1_afterWords_digits (n : ℕ) :
    (cvqcPrivate1_afterWords n).digits = thresholdBits (n + 1) (powerInverseSqrtTwoFloor (n + 1)) := by
  obtain ⟨hValue, _, hLength, hDigits⟩ := cvqcPrivate1_afterWords_invariant n
  rw [hValue] at hDigits
  apply eq_of_length_eq_value_eq (hLength.trans (thresholdBits_length _ _).symm)
  rw [← thresholdNumber_eq_value (thresholdBits _ _), thresholdNumber_thresholdBits]
  · exact hDigits
  · exact (rootPrefix_bounds n).1

private inductive cvqcPrivate1_Stack where
  | input | root | remainder | output | rootRev | remainderRev | diffRev
  deriving DecidableEq

private instance cvqcPrivate1_instFintypeStack : Fintype cvqcPrivate1_Stack where
  elems := {.input, .root, .remainder, .output, .rootRev, .remainderRev, .diffRev}
  complete s := by cases s <;> decide

private inductive cvqcPrivate1_Label where
  | main | loop | subtract (borrow : Bool) | restoreRoot (borrow : Bool)
  | restoreRemainder (borrow : Bool) | discardRemainder (borrow : Bool)
  | finishRoot | finishRemainder
  deriving DecidableEq

private instance cvqcPrivate1_instFintypeLabel : Fintype cvqcPrivate1_Label where
  elems := {.main, .loop, .subtract false, .subtract true, .restoreRoot false,
    .restoreRoot true, .restoreRemainder false, .restoreRemainder true,
    .discardRemainder false, .discardRemainder true, .finishRoot, .finishRemainder}
  complete l := by cases l <;> first | decide | rename_i b; cases b <;> decide

private def cvqcPrivate1_savedRemainder (borrow : Bool) : cvqcPrivate1_Stack :=
  if borrow then .remainderRev else .diffRev

private def cvqcPrivate1_leftover (borrow : Bool) : cvqcPrivate1_Stack :=
  if borrow then .diffRev else .remainderRev

private def cvqcPrivate1_initialWrites : List (cvqcPrivate1_Stack × Bool) :=
  [(.root, false), (.root, true), (.remainder, false), (.remainder, true), (.output, true)]

private def cvqcPrivate1_rootWrites (borrow : Bool) : List (cvqcPrivate1_Stack × Bool) :=
  [(.root, !borrow), (.output, !borrow)]

private def cvqcPrivate1_remainderWrites (borrow : Bool) : List (cvqcPrivate1_Stack × Bool) :=
  [(.remainder, !borrow), (.remainder, !borrow)]

private def cvqcPrivate1_program : cvqcPrivate1_Label → Stmt cvqcPrivate1_Stack cvqcPrivate1_Label
  | .main => onPop .input (fun _ => write cvqcPrivate1_initialWrites (jump .loop)) .halt
  | .loop => onPop .input (fun _ => jump (.subtract true)) (jump .finishRoot)
  | .subtract b => subtractLoop .remainder .root .remainderRev .rootRev .diffRev
      .subtract (fun b => write [(.root, false)] (jump (.restoreRoot b))) b
  | .restoreRoot b => sweep .rootRev (fun bit => [(.root, bit)]) (.restoreRoot b)
      (write (cvqcPrivate1_rootWrites b) (jump (.restoreRemainder b)))
  | .restoreRemainder b => sweep (cvqcPrivate1_savedRemainder b) (fun bit => [(.remainder, bit)])
      (.restoreRemainder b) (write (cvqcPrivate1_remainderWrites b) (jump (.discardRemainder b)))
  | .discardRemainder b => sweep (cvqcPrivate1_leftover b) (fun _ => []) (.discardRemainder b) (jump .loop)
  | .finishRoot => sweep .root (fun _ => []) .finishRoot (jump .finishRemainder)
  | .finishRemainder => sweep .remainder (fun _ => []) .finishRemainder .halt

private abbrev cvqcPrivate1_Config := Cfg cvqcPrivate1_Stack cvqcPrivate1_Label
private abbrev cvqcPrivate1_Run (a b : cvqcPrivate1_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate1_program) a (some b) t

private def cvqcPrivate1_store (input root remainder digits rootRev remainderRev diffRev : List Bool) :
    Stacks cvqcPrivate1_Stack
  | .input => input
  | .root => root
  | .remainder => remainder
  | .output => digits
  | .rootRev => rootRev
  | .remainderRev => remainderRev
  | .diffRev => diffRev

private def cvqcPrivate1_live (input : List Bool) (s : cvqcPrivate1_Words) : Stacks cvqcPrivate1_Stack :=
  cvqcPrivate1_store input s.root s.remainder s.digits [] [] []

private def cvqcPrivate1_finish (digits : List Bool) : cvqcPrivate1_Config := ⟨none, none, cvqcPrivate1_store [] [] [] digits [] [] []⟩

private def cvqcPrivate1_initial (input : List Bool) : cvqcPrivate1_Config := cfg .main (cvqcPrivate1_store input [] [] [] [] [] [])

private def cvqcPrivate1_enter (bit : Bool) (input : List Bool) :
    cvqcPrivate1_Run (cvqcPrivate1_initial (bit :: input)) (cfg .loop (cvqcPrivate1_live input cvqcPrivate1_firstWords)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate1_program .main) none _) = _
  rw [cvqcPrivate1_program, stepAux_onPop]
  change some (stepAux (write cvqcPrivate1_initialWrites (jump cvqcPrivate1_Label.loop)) (some bit) _) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate1_enterIteration (bit : Bool) (input : List Bool) (s : cvqcPrivate1_Words) :
    cvqcPrivate1_Run (cfg .loop (cvqcPrivate1_live (bit :: input) s)) (cfg (.subtract true) (cvqcPrivate1_live input s)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate1_program .loop) none _) = _
  rw [cvqcPrivate1_program, stepAux_onPop]
  change some (stepAux (jump (cvqcPrivate1_Label.subtract true)) (some bit) _) = _
  rw [stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate1_scratchAfterSubtract (input : List Bool) (s : cvqcPrivate1_Words) : Stacks cvqcPrivate1_Stack :=
  cvqcPrivate1_store input [false] [] s.digits s.root.reverse s.remainder.reverse
    (subtract s.remainder s.root true).1.reverse

private def cvqcPrivate1_runSubtract (input : List Bool) (s : cvqcPrivate1_Words) (h : s.remainder.length = s.root.length) :
    cvqcPrivate1_Run (cfg (.subtract true) (cvqcPrivate1_live input s))
      (cfg (.restoreRoot (subtract s.remainder s.root true).2) (cvqcPrivate1_scratchAfterSubtract input s))
      (s.root.length + 1) := by
  let S := cvqcPrivate1_live input s
  let d := subtract s.remainder s.root true
  have hRun := subtractExecution cvqcPrivate1_program cvqcPrivate1_Stack.remainder cvqcPrivate1_Stack.root
    cvqcPrivate1_Stack.remainderRev cvqcPrivate1_Stack.rootRev cvqcPrivate1_Stack.diffRev cvqcPrivate1_Label.subtract
    (fun b => write [(.root, false)] (jump (.restoreRoot b))) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    true S h
  have hStore :
      deposit (subtractWrites cvqcPrivate1_Stack.remainderRev cvqcPrivate1_Stack.rootRev cvqcPrivate1_Stack.diffRev s.remainder s.root true)
        (clearInputs S .remainder .root) =
      cvqcPrivate1_store input [] [] s.digits s.root.reverse s.remainder.reverse d.1.reverse := by
    funext k
    rw [deposit_apply, subtractWrites_filter _ _ _ (by decide) (by decide) (by decide) _ _ h]
    cases k <;> simp [S, cvqcPrivate1_live, cvqcPrivate1_store, clearInputs, d]
  change cvqcPrivate1_Run _ (stepAux (write [(.root, false)] (jump (.restoreRoot d.2))) none
    (deposit (subtractWrites cvqcPrivate1_Stack.remainderRev cvqcPrivate1_Stack.rootRev cvqcPrivate1_Stack.diffRev s.remainder s.root true)
      (clearInputs S .remainder .root))) (s.remainder.length + 1) at hRun
  rw [hStore, stepAux_write, stepAux_jump] at hRun
  have hOut : deposit [(cvqcPrivate1_Stack.root, false)]
      (cvqcPrivate1_store input [] [] s.digits s.root.reverse s.remainder.reverse d.1.reverse) =
      cvqcPrivate1_scratchAfterSubtract input s := by
    funext k
    cases k <;> rfl
  rwa [hOut, h] at hRun

private def cvqcPrivate1_rootAfterRestore (input : List Bool) (s : cvqcPrivate1_Words) (borrow : Bool) (d : List Bool) :
    Stacks cvqcPrivate1_Stack :=
  cvqcPrivate1_store input ((!borrow) :: (s.root ++ [false])) [] ((!borrow) :: s.digits)
    [] s.remainder.reverse d.reverse

private def cvqcPrivate1_runRestoreRoot (input : List Bool) (s : cvqcPrivate1_Words) (b : Bool) (d : List Bool) :
    cvqcPrivate1_Run (cfg (.restoreRoot b) (cvqcPrivate1_store input [false] [] s.digits s.root.reverse s.remainder.reverse
      d.reverse)) (cfg (.restoreRemainder b) (cvqcPrivate1_rootAfterRestore input s b d)) (s.root.length + 1) := by
  let S := cvqcPrivate1_store input [false] [] s.digits s.root.reverse s.remainder.reverse d.reverse
  have hRun := transferExecution cvqcPrivate1_program cvqcPrivate1_Stack.rootRev cvqcPrivate1_Stack.root (.restoreRoot b)
    (write (cvqcPrivate1_rootWrites b) (jump (.restoreRemainder b))) rfl (by decide) S
  have hStore : Function.update (Function.update S .rootRev []) .root
      ((S .rootRev).reverse ++ S .root) =
      cvqcPrivate1_store input (s.root ++ [false]) [] s.digits [] s.remainder.reverse d.reverse := by
    funext k
    cases k <;> simp [S, cvqcPrivate1_store]
  rw [hStore, stepAux_write, stepAux_jump] at hRun
  have hOut : deposit (cvqcPrivate1_rootWrites b) (cvqcPrivate1_store input (s.root ++ [false]) [] s.digits
      [] s.remainder.reverse d.reverse) = cvqcPrivate1_rootAfterRestore input s b d := by
    funext k
    cases k <;> rfl
  rw [hOut] at hRun
  simpa [S, cvqcPrivate1_store] using hRun

private def cvqcPrivate1_remainderAfterRestore (input : List Bool) (s : cvqcPrivate1_Words) (b : Bool) (d : List Bool) :
    Stacks cvqcPrivate1_Stack :=
  let r := (!b) :: (!b) :: (if b then s.remainder else d)
  cvqcPrivate1_store input ((!b) :: (s.root ++ [false])) r ((!b) :: s.digits) []
    (if b then [] else s.remainder.reverse) (if b then d.reverse else [])

private def cvqcPrivate1_runRestoreRemainder (input : List Bool) (s : cvqcPrivate1_Words) (b : Bool) (d : List Bool)
    (hR : s.remainder.length = s.root.length) (hD : d.length = s.remainder.length) :
    cvqcPrivate1_Run (cfg (.restoreRemainder b) (cvqcPrivate1_rootAfterRestore input s b d))
      (cfg (.discardRemainder b) (cvqcPrivate1_remainderAfterRestore input s b d)) (s.root.length + 1) := by
  let S := cvqcPrivate1_rootAfterRestore input s b d
  have hRun := transferExecution cvqcPrivate1_program (cvqcPrivate1_savedRemainder b) cvqcPrivate1_Stack.remainder (.restoreRemainder b)
    (write (cvqcPrivate1_remainderWrites b) (jump (.discardRemainder b))) rfl
    (by cases b <;> decide) S
  rw [stepAux_write, stepAux_jump] at hRun
  have hOut : deposit (cvqcPrivate1_remainderWrites b)
      (Function.update (Function.update S (cvqcPrivate1_savedRemainder b) []) .remainder
        ((S (cvqcPrivate1_savedRemainder b)).reverse ++ S .remainder)) =
      cvqcPrivate1_remainderAfterRestore input s b d := by
    funext k
    cases b <;> cases k <;>
      simp [S, cvqcPrivate1_rootAfterRestore, cvqcPrivate1_remainderAfterRestore, cvqcPrivate1_savedRemainder, cvqcPrivate1_remainderWrites, cvqcPrivate1_store,
        deposit]
  rw [hOut] at hRun
  cases b <;> simpa [S, cvqcPrivate1_rootAfterRestore, cvqcPrivate1_store, cvqcPrivate1_savedRemainder, hR, hD] using hRun

private def cvqcPrivate1_runDiscardRemainder (input : List Bool) (s : cvqcPrivate1_Words) (b : Bool) (d : List Bool)
    (hR : s.remainder.length = s.root.length) (hD : d.length = s.remainder.length) :
    cvqcPrivate1_Run (cfg (.discardRemainder b) (cvqcPrivate1_remainderAfterRestore input s b d))
      (cfg .loop (cvqcPrivate1_store input ((!b) :: (s.root ++ [false]))
        ((!b) :: (!b) :: (if b then s.remainder else d)) ((!b) :: s.digits) [] [] []))
      (s.root.length + 1) := by
  let S := cvqcPrivate1_remainderAfterRestore input s b d
  have hRun := discardExecution cvqcPrivate1_program (cvqcPrivate1_leftover b) (.discardRemainder b) (jump .loop) rfl S
  rw [stepAux_jump] at hRun
  have hOut : Function.update S (cvqcPrivate1_leftover b) [] =
      cvqcPrivate1_store input ((!b) :: (s.root ++ [false])) ((!b) :: (!b) :: (if b then s.remainder else d))
        ((!b) :: s.digits) [] [] [] := by
    funext k
    cases b <;> cases k <;> rfl
  rw [hOut] at hRun
  cases b <;>
    simpa [S, cvqcPrivate1_remainderAfterRestore, cvqcPrivate1_store, cvqcPrivate1_leftover, hR, hD] using hRun

private def cvqcPrivate1_iterationRun (bit : Bool) (input : List Bool) (s : cvqcPrivate1_Words)
    (h : s.remainder.length = s.root.length) :
    cvqcPrivate1_Run (cfg .loop (cvqcPrivate1_live (bit :: input) s)) (cfg .loop (cvqcPrivate1_live input s.cvqcPrivate1_step))
      (4 * (s.root.length + 1) + 1) := by
  let d := subtract s.remainder s.root true
  have hLen := subtract_length h true
  have hRun := thenRun (cvqcPrivate1_enterIteration bit input s)
    (thenRun (cvqcPrivate1_runSubtract input s h)
      (thenRun (cvqcPrivate1_runRestoreRoot input s d.2 d.1)
        (thenRun (cvqcPrivate1_runRestoreRemainder input s d.2 d.1 h hLen)
          (cvqcPrivate1_runDiscardRemainder input s d.2 d.1 h hLen))))
  change cvqcPrivate1_Run _ (cfg .loop (cvqcPrivate1_live input s.cvqcPrivate1_step)) _ at hRun
  exact weaken hRun (by omega)

private def cvqcPrivate1_finishRun (s : cvqcPrivate1_Words) :
    cvqcPrivate1_Run (cfg .loop (cvqcPrivate1_live [] s)) (cvqcPrivate1_finish s.digits) (1 + (s.root.length + 1) + (s.remainder.length + 1)) := by
  let S := cvqcPrivate1_live [] s
  let S' := cvqcPrivate1_store [] [] s.remainder s.digits [] [] []
  have hBegin : cvqcPrivate1_Run (cfg .loop S) (cfg .finishRoot S) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate1_program .loop) none S) = _
    rw [cvqcPrivate1_program, stepAux_onPop]
    rfl
  have hRoot := discardExecution cvqcPrivate1_program cvqcPrivate1_Stack.root .finishRoot (jump .finishRemainder) rfl S
  rw [stepAux_jump] at hRoot
  have hS' : Function.update S .root [] = S' := by
    funext k
    cases k <;> rfl
  rw [hS'] at hRoot
  have hRem := discardExecution cvqcPrivate1_program cvqcPrivate1_Stack.remainder .finishRemainder .halt rfl S'
  have hFinal : Function.update S' .remainder [] = cvqcPrivate1_store [] [] [] s.digits [] [] [] := by
    funext k
    cases k <;> rfl
  rw [hFinal] at hRem
  exact thenRun (thenRun hBegin hRoot) hRem

private def cvqcPrivate1_loopRun (input : List Bool) (s : cvqcPrivate1_Words) (cap : ℕ)
    (hWidth : s.remainder.length = s.root.length) (hCap : s.root.length + 2 * input.length ≤ cap) :
    cvqcPrivate1_Run (cfg .loop (cvqcPrivate1_live input s)) (cvqcPrivate1_finish ((cvqcPrivate1_Words.cvqcPrivate1_step^[input.length]) s).digits)
      (input.length * (4 * (cap + 1) + 1) + (2 * (cap + 1) + 1)) := by
  induction input generalizing s with
  | nil =>
    simp only [List.length_nil, Function.iterate_zero, id_eq, Nat.zero_mul, Nat.zero_add] at *
    exact weaken (cvqcPrivate1_finishRun s) (by omega)
  | cons bit input ih =>
    have hNext := s.cvqcPrivate1_step_width hWidth
    have hCap' : s.cvqcPrivate1_step.root.length + 2 * input.length ≤ cap := by
      simp only [List.length_cons] at hCap
      omega
    have hTail := ih s.cvqcPrivate1_step (hNext.2.1.trans hNext.1.symm) hCap'
    have hRun := thenRun (cvqcPrivate1_iterationRun bit input s hWidth) hTail
    rw [List.length_cons, Function.iterate_succ_apply]
    apply weaken hRun
    rw [Nat.add_mul]
    simp only [Nat.one_mul]
    simp only [List.length_cons] at hCap
    omega

/-- The finite-stack machine underlying the binary root computation. -/
def binaryRootMachine : FinTM2 where
  K := cvqcPrivate1_Stack
  Γ _ := Bool
  k₀ := .input
  k₁ := .output
  Λ := cvqcPrivate1_Label
  main := .main
  σ := Option Bool
  initialState := none
  m := cvqcPrivate1_program

private abbrev cvqcPrivate1_machine : FinTM2 := binaryRootMachine

private theorem cvqcPrivate1_initList_machine (input : Str) : initList cvqcPrivate1_machine input = cvqcPrivate1_initial input := by
  change (⟨some cvqcPrivate1_Label.main, none, (initList cvqcPrivate1_machine input).stk⟩ : cvqcPrivate1_Config) =
    ⟨some cvqcPrivate1_Label.main, none, cvqcPrivate1_store input [] [] [] [] [] []⟩
  congr 1
  funext k
  cases k <;> rfl

private theorem cvqcPrivate1_haltList_machine (output : Str) : haltList cvqcPrivate1_machine output = cvqcPrivate1_finish output := by
  change (⟨none, none, (haltList cvqcPrivate1_machine output).stk⟩ : cvqcPrivate1_Config) =
    ⟨none, none, cvqcPrivate1_store [] [] [] output [] [] []⟩
  congr 1
  funext k
  cases k <;> rfl

private def cvqcPrivate1_machineRun (input : Str) :
    cvqcPrivate1_Run (cvqcPrivate1_initial input)
      (cvqcPrivate1_finish (thresholdBits input.length (powerInverseSqrtTwoFloor input.length)))
      (10 * (input.length + 2) ^ 2) := by
  cases input with
  | nil =>
    have hStep : cvqcPrivate1_Run (cvqcPrivate1_initial []) (cvqcPrivate1_finish []) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate1_program .main) none _) = _
      rw [cvqcPrivate1_program, stepAux_onPop]
      rfl
    exact weaken hStep (by decide)
  | cons bit input =>
    let N := input.length
    let cap := 2 * (N + 1)
    have hLoop := cvqcPrivate1_loopRun input cvqcPrivate1_firstWords cap rfl (by simp [cap, N, cvqcPrivate1_firstWords]; omega)
    have hExec := thenRun (cvqcPrivate1_enter bit input) hLoop
    have hTime : 1 + (N * (4 * (cap + 1) + 1) + (2 * (cap + 1) + 1)) ≤
        10 * ((bit :: input).length + 2) ^ 2 := by
      change _ ≤ 10 * (N + 1 + 2) ^ 2
      dsimp [cap]
      nlinarith
    have hDigits := cvqcPrivate1_afterWords_digits N
    change cvqcPrivate1_Run _ (cvqcPrivate1_finish (cvqcPrivate1_afterWords N).digits) _ at hExec
    rw [hDigits] at hExec
    exact weaken hExec hTime

/-- Compute the binary digits of `floor(2^precision / √2)` from a string of length
`precision` in polynomial time. The machine depends only on the length of its input,
and writes its result in little-endian order with exactly that length. -/
noncomputable def binaryRootComputation :
    TM2ComputableInPolyTime (id : Str → Str) id (fun input : Str =>
      thresholdBits input.length (powerInverseSqrtTwoFloor input.length)) where
  tm := cvqcPrivate1_machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 10 * (Polynomial.X + 2) ^ 2
  outputsFun input := by
    change cvqcPrivate1_Run (initList cvqcPrivate1_machine (input.map id))
      (haltList cvqcPrivate1_machine ((thresholdBits input.length (powerInverseSqrtTwoFloor input.length)).map id))
      ((10 * (Polynomial.X + 2) ^ 2 : Polynomial ℕ).eval input.length)
    simpa [id, cvqcPrivate1_initList_machine, cvqcPrivate1_haltList_machine] using cvqcPrivate1_machineRun input

theorem binaryRoot_polytime :
    PolyTimeComputable (fun input : Str =>
      thresholdBits input.length (powerInverseSqrtTwoFloor input.length)) :=
  ⟨binaryRootComputation⟩

end QSampVerif.DyadicTickets

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCompilerLayout


set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms ReversibleBitGate
open scoped Matrix

/-- The comparator, two logical wires, and the zero and borrowed gate wires. -/
def width (bits : ℕ) : ℕ := 3 * (bits + 1) + 7

def comparator (bits : ℕ) : Fin (3 * (bits + 1) + 3) ↪ Fin (width bits) :=
  Fin.castLEEmb (by unfold width; omega)

def tickets (bits : ℕ) : Fin bits ↪ Fin (width bits) :=
  Fin.castLEEmb (by unfold width; omega)

def data (bits : ℕ) : Fin (width bits) := ⟨3 * (bits + 1) + 3, by unfold width; omega⟩
def phase (bits : ℕ) : Fin (width bits) := ⟨3 * (bits + 1) + 4, by unfold width; omega⟩
def zero (bits : ℕ) : Fin (width bits) := ⟨3 * (bits + 1) + 5, by unfold width; omega⟩
def spare (bits : ℕ) : Fin (width bits) := ⟨3 * (bits + 1) + 6, by unfold width; omega⟩

@[simp] theorem comparator_val (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    (comparator bits j).val = j.val := rfl
@[simp] theorem ticket_val (bits : ℕ) (j : Fin bits) : (tickets bits j).val = j.val := rfl
@[simp] theorem data_val (bits : ℕ) : (data bits).val = 3 * (bits + 1) + 3 := rfl
@[simp] theorem phase_val (bits : ℕ) : (phase bits).val = 3 * (bits + 1) + 4 := rfl
@[simp] theorem zero_val (bits : ℕ) : (zero bits).val = 3 * (bits + 1) + 5 := rfl
@[simp] theorem spare_val (bits : ℕ) : (spare bits).val = 3 * (bits + 1) + 6 := rfl

@[simp] theorem comparator_ne_data (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    comparator bits j ≠ data bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [comparator_val, data_val] at hv
  exact (Nat.ne_of_lt j.isLt) hv

@[simp] theorem comparator_ne_phase (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    comparator bits j ≠ phase bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [comparator_val, phase_val] at hv
  omega

@[simp] theorem comparator_ne_zero (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    comparator bits j ≠ zero bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [comparator_val, zero_val] at hv
  omega

@[simp] theorem comparator_ne_spare (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) :
    comparator bits j ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [comparator_val, spare_val] at hv
  omega

@[simp] theorem data_ne_phase (bits : ℕ) : data bits ≠ phase bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [data_val, phase_val] at hv
  omega

@[simp] theorem data_ne_zero (bits : ℕ) : data bits ≠ zero bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [data_val, zero_val] at hv
  omega

@[simp] theorem data_ne_spare (bits : ℕ) : data bits ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [data_val, spare_val] at hv
  omega

@[simp] theorem phase_ne_zero (bits : ℕ) : phase bits ≠ zero bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [phase_val, zero_val] at hv
  omega

@[simp] theorem phase_ne_spare (bits : ℕ) : phase bits ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [phase_val, spare_val] at hv
  omega

@[simp] theorem zero_ne_spare (bits : ℕ) : zero bits ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  simp only [zero_val, spare_val] at hv
  omega

/-- Assign arbitrary data, phase and ticket bits, with all remaining wires set to zero. -/
def basis (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) : Qubits (width bits) :=
  fun j => if h : j.val < bits then t ⟨j.val, h⟩ else
    if j = data bits then d.1 else if j = phase bits then d.2 else false

@[simp] theorem basis_ticket (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (j : Fin bits) :
    basis bits d t (tickets bits j) = t j := by
  simp [basis, j.isLt]
@[simp] theorem basis_data (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t (data bits) = d.1 := by
  have h : ¬ (data bits).val < bits := by simp only [data_val]; omega
  simp only [basis, dif_neg h, if_true]
@[simp] theorem basis_phase (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t (phase bits) = d.2 := by
  have h : ¬ (phase bits).val < bits := by simp only [phase_val]; omega
  simp only [basis, dif_neg h, if_neg (data_ne_phase bits).symm, if_true]

theorem basis_of_other (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (j : Fin (width bits))
    (hj : bits ≤ j.val) (hd : j ≠ data bits) (hp : j ≠ phase bits) :
    basis bits d t j = false := by
  simp [basis, Nat.not_lt.mpr hj, hd, hp]

@[simp] theorem basis_zero (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t (zero bits) = false :=
  basis_of_other bits d t _ (by simp only [zero_val]; omega) (data_ne_zero bits).symm
    (phase_ne_zero bits).symm
@[simp] theorem basis_spare (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t (spare bits) = false :=
  basis_of_other bits d t _ (by simp only [spare_val]; omega) (data_ne_spare bits).symm
    (phase_ne_spare bits).symm

theorem basis_clean_comparator (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (j : ℕ)
    (hj : bits ≤ j) (hRange : j ≤ 3 * (bits + 1) + 2) :
    restrictBasis (comparator bits) (basis bits d t) j = false := by
  rw [restrictBasis, dif_pos (by omega)]
  exact basis_of_other bits d t _ hj (comparator_ne_data bits _) (comparator_ne_phase bits _)

theorem basis_comparator_ticket (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (j : Fin bits) :
    restrictBasis (comparator bits) (basis bits d t) j.val = t j := by
  rw [restrictBasis, dif_pos (by have := j.isLt; omega)]
  exact basis_ticket bits d t j

theorem basis_ticketNumber (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    ticketNumber (restrictBasis (comparator bits) (basis bits d t)) 0 bits = (ticketEquiv bits t).val := by
  rw [ticketNumber_list_ofFn]
  simp only [Nat.zero_add]
  change thresholdNumber (List.ofFn (fun j : Fin bits => restrictBasis (comparator bits) (basis bits d t) j.val)) =
    (ticketOfBits bits t).val
  rw [ticketOfBits_val]
  congr 2
  funext j
  exact basis_comparator_ticket bits d t j

theorem update_basis_phase (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) (p : Bool) :
    Function.update (basis bits d t) (phase bits) p = basis bits (d.1, p) t := by
  funext j
  by_cases h : j = phase bits
  · subst j
    simp
  · simp [basis, h]

theorem mem_ticketRange (bits : ℕ) (j : Fin (width bits)) :
    j ∈ Set.range (tickets bits) ↔ j.val < bits := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.isLt
  · intro h
    exact ⟨⟨j.val,h⟩, Fin.ext rfl⟩

theorem data_not_mem_ticketRange (bits : ℕ) : data bits ∉ Set.range (tickets bits) := by
  rw [mem_ticketRange, data_val]
  omega
theorem phase_not_mem_ticketRange (bits : ℕ) : phase bits ∉ Set.range (tickets bits) := by
  rw [mem_ticketRange, phase_val]
  omega

/-- Initialize all spectator workspace, retaining exactly the two logical bits. -/
def spectators (bits : ℕ) : (Bool × Bool) ↪ TicketSpectators (tickets bits) where
  toFun d j := basis bits d (fun _ => false) j.val
  inj' := by
    intro d d' h
    apply Prod.ext
    · have he := congrFun h ⟨data bits, data_not_mem_ticketRange bits⟩
      simpa only [basis_data] using he
    · have he := congrFun h ⟨phase bits, phase_not_mem_ticketRange bits⟩
      simpa only [basis_phase] using he

theorem basis_eq_ticketAssembly (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    basis bits d t = (ticketWireBasisEquiv (tickets bits)).symm (spectators bits d, t) := by
  let e := ticketWireBasisEquiv (tickets bits)
  apply e.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    have hj : ¬ j.val.val < bits := fun h => j.property ((mem_ticketRange bits j.val).mpr h)
    change basis bits d t j.val = basis bits d (fun _ => false) j.val
    simp only [basis, dif_neg hj]
  · funext j
    exact basis_ticket bits d t j

/-- The clean comparator subspace with unconstrained ticket register. -/
noncomputable def basisEmbedding (bits : ℕ) : ((Bool × Bool) × Qubits bits) ↪ Qubits (width bits) where
  toFun p := basis bits p.1 p.2
  inj' := by
    intro p q h
    change basis bits p.1 p.2 = basis bits q.1 q.2 at h
    rw [basis_eq_ticketAssembly, basis_eq_ticketAssembly] at h
    have h' := (ticketWireBasisEquiv (tickets bits)).symm.injective h
    have ht := congrArg (fun x : TicketSpectators (tickets bits) × Qubits bits => x.2) h'
    exact Prod.ext ((spectators bits).injective (congrArg Prod.fst h')) ht

/-- Initialize the ticket, scratch and borrowed wires to zero. -/
noncomputable def initialization (bits : ℕ) : Matrix (Qubits (width bits)) (Bool × Bool) ℝ :=
  (ticketWireInclusion (tickets bits) (fun t => if t = (fun _ => false) then 1 else 0)).submatrix
    id (spectators bits)

theorem initialization_isometry (bits : ℕ) : (initialization bits)ᴴ * initialization bits = 1 :=
  ticketWireInclusion_zero_clean_isometry (tickets bits) (spectators bits)

theorem initialization_apply (bits : ℕ) (x : Qubits (width bits)) (d : Bool × Bool) :
    initialization bits x d = if x = basis bits d (fun _ => false) then 1 else 0 := by
  let e := ticketWireBasisEquiv (tickets bits)
  change (if (e x).1 = spectators bits d then
      if (e x).2 = (fun _ => false) then (1 : ℝ) else 0 else 0) = _
  rw [← ite_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨hs, ht⟩
    rw [basis_eq_ticketAssembly]
    change x = e.symm (spectators bits d, fun _ => false)
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext hs ht
  · intro h
    rw [basis_eq_ticketAssembly] at h
    have he := congrArg e h
    rw [Equiv.apply_symm_apply] at he
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- Include the clean comparator workspace with arbitrary data, phase, and ticket amplitudes. -/
noncomputable def cleanInclusion (bits : ℕ) :
    Matrix (Qubits (width bits)) ((Bool × Bool) × Qubits bits) ℝ :=
  (1 : Matrix (Qubits (width bits)) (Qubits (width bits)) ℝ).submatrix id (basisEmbedding bits)

@[simp] theorem cleanInclusion_apply (bits : ℕ) (x : Qubits (width bits))
    (p : (Bool × Bool) × Qubits bits) :
    cleanInclusion bits x p = if x = basis bits p.1 p.2 then 1 else 0 := Matrix.one_apply

/-- The tested pattern is zero on every ticket wire. -/
def zeroPattern (bits : ℕ) : List (Fin (width bits) × Bool) :=
  (List.finRange bits).map (fun j => (tickets bits j, false))

@[simp] theorem zeroPattern_length (bits : ℕ) : (zeroPattern bits).length = bits := by
  simp [zeroPattern]

/-- Reuse the comparator workspace from index `bits + 1` through index `2 * bits + 1`. -/
def reflectionFlags (bits : ℕ) : Fin ((zeroPattern bits).length + 1) ↪ Fin (width bits) where
  toFun j := ⟨bits + 1 + j.val, by have hj := j.isLt; simp only [zeroPattern_length] at hj; unfold width; omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp] theorem reflectionFlags_val (bits : ℕ) (j : Fin ((zeroPattern bits).length + 1)) :
    (reflectionFlags bits j).val = bits + 1 + j.val := rfl

private theorem cvqcPrivate2_flag_bound (bits : ℕ) (j : Fin ((zeroPattern bits).length + 1)) :
    (reflectionFlags bits j).val ≤ 2 * bits + 1 := by
  have hj := j.isLt
  simp only [zeroPattern_length] at hj
  simp only [reflectionFlags_val]
  omega

private theorem cvqcPrivate2_flag_ne_zero (bits : ℕ) (j : Fin ((zeroPattern bits).length + 1)) :
    reflectionFlags bits j ≠ zero bits := by
  intro h
  have hv := congrArg Fin.val h
  have hBound := cvqcPrivate2_flag_bound bits j
  simp only [zero_val] at hv
  omega

private theorem cvqcPrivate2_flag_ne_spare (bits : ℕ) (j : Fin ((zeroPattern bits).length + 1)) :
    reflectionFlags bits j ≠ spare bits := by
  intro h
  have hv := congrArg Fin.val h
  have hBound := cvqcPrivate2_flag_bound bits j
  simp only [spare_val] at hv
  omega

private theorem cvqcPrivate2_zeroPattern_mem (bits : ℕ) (p : Fin (width bits) × Bool) (hp : p ∈ zeroPattern bits) :
    ∃ j : Fin bits, p = (tickets bits j, false) := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨j, rfl⟩

private theorem cvqcPrivate2_pattern_ne_zero (bits : ℕ) (p : Fin (width bits) × Bool) (hp : p ∈ zeroPattern bits) :
    p.1 ≠ zero bits := by
  obtain ⟨j, rfl⟩ := cvqcPrivate2_zeroPattern_mem bits p hp
  intro h
  have hv := congrArg Fin.val h
  simp only [ticket_val, zero_val] at hv
  omega

private theorem cvqcPrivate2_pattern_ne_spare (bits : ℕ) (p : Fin (width bits) × Bool) (hp : p ∈ zeroPattern bits) :
    p.1 ≠ spare bits := by
  obtain ⟨j, rfl⟩ := cvqcPrivate2_zeroPattern_mem bits p hp
  intro h
  have hv := congrArg Fin.val h
  simp only [ticket_val, spare_val] at hv
  omega

private theorem cvqcPrivate2_pattern_ne_flag (bits : ℕ) (p : Fin (width bits) × Bool) (hp : p ∈ zeroPattern bits)
    (f : Fin ((zeroPattern bits).length + 1)) : p.1 ≠ reflectionFlags bits f := by
  obtain ⟨j, rfl⟩ := cvqcPrivate2_zeroPattern_mem bits p hp
  intro h
  have hv := congrArg Fin.val h
  simp only [ticket_val, reflectionFlags_val] at hv
  omega

private theorem cvqcPrivate2_basis_flags (bits : ℕ) (d : Bool × Bool) (t : Qubits bits)
    (j : Fin ((zeroPattern bits).length + 1)) : basis bits d t (reflectionFlags bits j) = false := by
  have hBound := cvqcPrivate2_flag_bound bits j
  apply basis_of_other
  · simp only [reflectionFlags_val]
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [data_val] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [phase_val] at hv
    omega

private theorem cvqcPrivate2_basis_matches_zeroPattern (bits : ℕ) (d : Bool × Bool) (t : Qubits bits) :
    ((zeroPattern bits).all fun p => basis bits d t p.1 == p.2) = true ↔
      t = (fun _ => false) := by
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    funext j
    have hj : (tickets bits j, false) ∈ zeroPattern bits :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    simpa only [basis_ticket] using h _ hj
  · rintro rfl p hp
    obtain ⟨j, rfl⟩ := cvqcPrivate2_zeroPattern_mem bits p hp
    simp

/-- Test zero tickets with the same clean workspace throughout the compiler. -/
def reflectionWord (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.basisReflectionWord (zeroPattern bits) (reflectionFlags bits) (zero bits) (spare bits)

theorem reflectionWord_length (bits : ℕ) : (reflectionWord bits).length ≤ 126 * bits + 92 := by
  simpa only [reflectionWord, zeroPattern_length] using
    RealInstr.basisReflectionWord_length (zeroPattern bits) (reflectionFlags bits) (zero bits) (spare bits)

theorem reflectionWord_distinct (bits : ℕ) : ∀ g ∈ reflectionWord bits, g.DistinctWires :=
  RealInstr.basisReflectionWord_distinct _ _ _ _ (zero_ne_spare bits) (cvqcPrivate2_flag_ne_zero bits) (cvqcPrivate2_flag_ne_spare bits)
    (cvqcPrivate2_pattern_ne_zero bits) (cvqcPrivate2_pattern_ne_spare bits) (cvqcPrivate2_pattern_ne_flag bits)

/-- On the invariant clean workspace, the reflection flips exactly the zero-ticket amplitudes. -/
theorem reflectionWord_matrix_column (bits : ℕ) (x : Qubits (width bits))
    (d : Bool × Bool) (t : Qubits bits) :
    RealInstr.wordMatrix (reflectionWord bits) x (basis bits d t) =
      if x = basis bits d t then (if t = (fun _ => false) then -1 else 1) else 0 := by
  rw [reflectionWord, RealInstr.basisReflectionWord_matrix_column _ _ _ _ (zero_ne_spare bits)
    (cvqcPrivate2_flag_ne_zero bits) (cvqcPrivate2_flag_ne_spare bits) (cvqcPrivate2_pattern_ne_zero bits) (cvqcPrivate2_pattern_ne_spare bits)
    (cvqcPrivate2_pattern_ne_flag bits) x (basis bits d t) (basis_zero bits d t) (cvqcPrivate2_basis_flags bits d t)]
  simp only [cvqcPrivate2_basis_matches_zeroPattern bits d t]

/-- Initialize the tickets within the clean comparator subspace. -/
def cleanTicketInitialization (bits : ℕ) : Matrix ((Bool × Bool) × Qubits bits) (Bool × Bool) ℝ :=
  ticketInclusion (fun t => if t = (fun _ => false) then 1 else 0)

@[simp] theorem cleanTicketInitialization_apply (bits : ℕ) (p : (Bool × Bool) × Qubits bits)
    (d : Bool × Bool) :
    cleanTicketInitialization bits p d = if p = (d, fun _ => false) then 1 else 0 := by
  change (if p.1 = d then if p.2 = (fun _ => false) then (1 : ℝ) else 0 else 0) = _
  simp only [Prod.ext_iff, ← ite_and]

theorem cleanTicketInitialization_isometry (bits : ℕ) :
    (cleanTicketInitialization bits)ᴴ * cleanTicketInitialization bits = 1 := by
  apply ticketInclusion_conjTranspose_mul_self
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem cleanInclusion_isometry (bits : ℕ) :
    (cleanInclusion bits)ᴴ * cleanInclusion bits = 1 := by
  unfold cleanInclusion
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  change
    (1 : Matrix (Qubits (width bits)) (Qubits (width bits)) ℝ).submatrix (basisEmbedding bits) (Equiv.refl _) *
    (1 : Matrix (Qubits (width bits)) (Qubits (width bits)) ℝ).submatrix (Equiv.refl _) (basisEmbedding bits) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_embedding]

theorem cleanInclusion_mul_cleanTicketInitialization (bits : ℕ) :
    cleanInclusion bits * cleanTicketInitialization bits = initialization bits := by
  ext x d
  rw [Matrix.mul_apply, initialization_apply]
  simp only [cleanTicketInitialization_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, cleanInclusion_apply]

/-- The zero-ticket projector inside the clean comparator subspace. -/
theorem cleanTicketInitialization_mul_adj (bits : ℕ) :
    cleanTicketInitialization bits * (cleanTicketInitialization bits)ᴴ =
      Matrix.diagonal (fun p : (Bool × Bool) × Qubits bits => if p.2 = (fun _ => false) then 1 else 0) := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply, cleanTicketInitialization_apply]
  by_cases hp : p.2 = (fun _ => false)
  · have he (d : Bool × Bool) : p = (d, fun _ => false) ↔ p.1 = d := by simp [Prod.ext_iff, hp]
    simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hp]
    have hq : q = (p.1, fun _ => false) ↔ p = q := by
      rw [← hp]
      exact eq_comm
    simp only [hq]
  · have he (d : Bool × Bool) : p ≠ (d, fun _ => false) := fun h => hp (congrArg Prod.snd h)
    simp [he, hp]

theorem reflectionWord_mul_cleanInclusion (bits : ℕ) :
    let J := cleanTicketInitialization bits
    RealInstr.wordMatrix (reflectionWord bits) * cleanInclusion bits =
      cleanInclusion bits * (1 - (2 : ℝ) • (J * Jᴴ)) := by
  dsimp only
  rw [cleanTicketInitialization_mul_adj, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  ext x p
  rw [Matrix.mul_apply]
  simp only [cleanInclusion_apply, Matrix.sub_apply, Matrix.smul_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, reflectionWord_matrix_column,
    Matrix.mul_diagonal, cleanInclusion_apply]
  by_cases hx : x = basis bits p.1 p.2
  · by_cases ht : p.2 = (fun _ => false) <;> norm_num [hx, ht]
  · simp [hx]

private def cvqcPrivate2_minusFlag (bits : ℕ) : Fin 1 ↪ Fin (width bits) where
  toFun _ := reflectionFlags bits 0
  inj' := by intro i j _; exact Subsingleton.elim i j

/-- The empty-pattern phase supplies the global negative sign of the amplifier. -/
def minusWord (bits : ℕ) : List (RealInstr (width bits)) :=
  RealInstr.basisReflectionWord [] (cvqcPrivate2_minusFlag bits) (zero bits) (spare bits)

theorem minusWord_length (bits : ℕ) : (minusWord bits).length ≤ 92 := by
  simpa only [minusWord, List.length_nil, Nat.mul_zero, Nat.zero_add] using
    RealInstr.basisReflectionWord_length [] (cvqcPrivate2_minusFlag bits) (zero bits) (spare bits)

theorem minusWord_distinct (bits : ℕ) : ∀ g ∈ minusWord bits, g.DistinctWires :=
  RealInstr.basisReflectionWord_distinct _ _ _ _ (zero_ne_spare bits) (fun _ => cvqcPrivate2_flag_ne_zero bits 0)
    (fun _ => cvqcPrivate2_flag_ne_spare bits 0) (by simp) (by simp) (by simp)

theorem minusWord_matrix_column (bits : ℕ) (x : Qubits (width bits))
    (d : Bool × Bool) (t : Qubits bits) :
    RealInstr.wordMatrix (minusWord bits) x (basis bits d t) =
      if x = basis bits d t then -1 else 0 := by
  unfold minusWord
  rw [RealInstr.basisReflectionWord_matrix_column [] (cvqcPrivate2_minusFlag bits) _ _ (zero_ne_spare bits)
    (fun _ => cvqcPrivate2_flag_ne_zero bits 0) (fun _ => cvqcPrivate2_flag_ne_spare bits 0) (by simp) (by simp) (by simp)
    x (basis bits d t) (basis_zero bits d t) (fun _ => cvqcPrivate2_basis_flags bits d t 0)]
  rfl

theorem minusWord_mul_cleanInclusion (bits : ℕ) :
    RealInstr.wordMatrix (minusWord bits) * cleanInclusion bits = -cleanInclusion bits := by
  ext x p
  rw [Matrix.mul_apply]
  simp only [cleanInclusion_apply, Matrix.neg_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, minusWord_matrix_column]
  split <;> simp_all

end QSampVerif.RealCompilerLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCompilerPlacement


set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Keep the data wires first, then the shared phase wire, then the common clean workspace. -/
def ambientWidth (n bits : ℕ) : ℕ := n + 1 + (3 * (bits + 1) + 5)

def ambientData (n bits : ℕ) : Fin n ↪ Fin (ambientWidth n bits) :=
  Fin.castLEEmb (by unfold ambientWidth; omega)

def ambientPhase (n bits : ℕ) : Fin (ambientWidth n bits) :=
  ⟨n, by unfold ambientWidth; omega⟩

def ambientBlank (n bits : ℕ) : Finset (Fin (ambientWidth n bits)) :=
  Finset.univ.filter (fun j => n < j.val)

def ambientZero (n bits : ℕ) : Fin (ambientWidth n bits) :=
  ⟨n + 1 + (3 * (bits + 1) + 3), by unfold ambientWidth; omega⟩

def ambientSpare (n bits : ℕ) : Fin (ambientWidth n bits) :=
  ⟨n + 1 + (3 * (bits + 1) + 4), by unfold ambientWidth; omega⟩

@[simp] theorem ambientData_val (n bits : ℕ) (i : Fin n) : (ambientData n bits i).val = i.val := rfl
@[simp] theorem ambientPhase_val (n bits : ℕ) : (ambientPhase n bits).val = n := rfl
@[simp] theorem ambientZero_val (n bits : ℕ) : (ambientZero n bits).val = n + 1 + (3 * (bits + 1) + 3) := rfl
@[simp] theorem ambientSpare_val (n bits : ℕ) :
    (ambientSpare n bits).val = n + 1 + (3 * (bits + 1) + 4) := rfl

@[simp] theorem ambientData_ne_phase (n bits : ℕ) (i : Fin n) : ambientData n bits i ≠ ambientPhase n bits := by
  intro h
  have he := congrArg Fin.val h
  exact (Nat.ne_of_lt i.isLt) he

@[simp] theorem ambientData_not_mem_blank (n bits : ℕ) (i : Fin n) :
    ambientData n bits i ∉ ambientBlank n bits := by
  simp [ambientBlank, Nat.not_lt_of_ge i.isLt.le]

@[simp] theorem ambientPhase_not_mem_blank (n bits : ℕ) : ambientPhase n bits ∉ ambientBlank n bits := by
  simp [ambientBlank]

@[simp] theorem ambientZero_mem_blank (n bits : ℕ) : ambientZero n bits ∈ ambientBlank n bits := by
  simp [ambientBlank]
  omega

@[simp] theorem ambientSpare_mem_blank (n bits : ℕ) : ambientSpare n bits ∈ ambientBlank n bits := by
  simp [ambientBlank]
  omega

@[simp] theorem ambientData_ne_spare (n bits : ℕ) (i : Fin n) : ambientData n bits i ≠ ambientSpare n bits :=
  fun h => ambientData_not_mem_blank n bits i (h ▸ ambientSpare_mem_blank n bits)

@[simp] theorem ambientPhase_ne_spare (n bits : ℕ) : ambientPhase n bits ≠ ambientSpare n bits :=
  fun h => ambientPhase_not_mem_blank n bits (h ▸ ambientSpare_mem_blank n bits)

@[simp] theorem ambientZero_ne_spare (n bits : ℕ) : ambientZero n bits ≠ ambientSpare n bits := by
  intro h
  have he := congrArg Fin.val h
  simp only [ambientZero_val, ambientSpare_val] at he
  omega

private def cvqcPrivate3_placeIndex {n : ℕ} (bits : ℕ) (i : Fin n) (j : Fin (width bits)) : ℕ :=
  if j.val < 3 * (bits + 1) + 3 then n + 1 + j.val else
  if j = data bits then i.val else if j = phase bits then n else n + 1 + (j.val - 2)

/-- Place the local compiler on the chosen data wire, the shared phase wire, and the common
workspace. The original data wires other than `i` are spectators. -/
def placement {n : ℕ} (bits : ℕ) (i : Fin n) : Fin (width bits) ↪ Fin (ambientWidth n bits) where
  toFun j := ⟨cvqcPrivate3_placeIndex bits i j, by
    have hI := i.isLt
    have hJ := j.isLt
    simp only [width] at hJ
    unfold cvqcPrivate3_placeIndex ambientWidth
    split_ifs <;> omega⟩
  inj' := by
    intro j k hjk
    have h := congrArg Fin.val hjk
    change cvqcPrivate3_placeIndex bits i j = cvqcPrivate3_placeIndex bits i k at h
    have hI := i.isLt
    have hJ := j.isLt
    have hK := k.isLt
    simp only [cvqcPrivate3_placeIndex, Fin.ext_iff, data_val, phase_val] at h
    apply Fin.ext
    split_ifs at h <;> omega

@[simp] theorem placement_data {n : ℕ} (bits : ℕ) (i : Fin n) :
    placement bits i (data bits) = ambientData n bits i := by
  apply Fin.ext
  simp [placement, cvqcPrivate3_placeIndex, ambientData]

@[simp] theorem placement_phase {n : ℕ} (bits : ℕ) (i : Fin n) :
    placement bits i (phase bits) = ambientPhase n bits := by
  apply Fin.ext
  simp [placement, cvqcPrivate3_placeIndex, ambientPhase, (data_ne_phase bits).symm]

@[simp] theorem placement_zero {n : ℕ} (bits : ℕ) (i : Fin n) :
    placement bits i (zero bits) = ambientZero n bits := by
  apply Fin.ext
  simp [placement, cvqcPrivate3_placeIndex, (data_ne_zero bits).symm, (phase_ne_zero bits).symm]

@[simp] theorem placement_spare {n : ℕ} (bits : ℕ) (i : Fin n) :
    placement bits i (spare bits) = ambientSpare n bits := by
  apply Fin.ext
  simp [placement, cvqcPrivate3_placeIndex, (data_ne_spare bits).symm, (phase_ne_spare bits).symm]

theorem placement_mem_ambientBlank {n : ℕ} (bits : ℕ) (i : Fin n) (j : Fin (width bits)) :
    placement bits i j ∈ ambientBlank n bits ↔ j ≠ data bits ∧ j ≠ phase bits := by
  by_cases hd : j = data bits
  · subst j
    have h := i.isLt
    simp [placement_data, ambientBlank, ambientData, show ¬ n < i.val by omega]
  by_cases hp : j = phase bits
  · subst j
    simp [placement_phase, ambientBlank, ambientPhase]
  simp only [ambientBlank, Finset.mem_filter, Finset.mem_univ, true_and]
  change n < cvqcPrivate3_placeIndex bits i j ↔ _
  have hAway : j ≠ data bits ∧ j ≠ phase bits := ⟨hd, hp⟩
  rw [iff_true_intro hAway]
  have hAfter (a : ℕ) : n < n + 1 + a := by omega
  by_cases hc : j.val < 3 * (bits + 1) + 3
  · simpa only [cvqcPrivate3_placeIndex, if_pos hc] using iff_true_intro (hAfter j.val)
  · simpa only [cvqcPrivate3_placeIndex, if_neg hc, if_neg hd, if_neg hp] using iff_true_intro (hAfter (j.val - 2))

theorem mem_placementRange {n : ℕ} (bits : ℕ) (i : Fin n) (j : Fin (ambientWidth n bits)) :
    j ∈ Set.range (placement bits i) ↔ j.val = i.val ∨ n ≤ j.val := by
  constructor
  · rintro ⟨k, rfl⟩
    change cvqcPrivate3_placeIndex bits i k = i.val ∨ n ≤ cvqcPrivate3_placeIndex bits i k
    unfold cvqcPrivate3_placeIndex
    split_ifs <;> omega
  · rintro (h | h)
    · exact ⟨data bits, (placement_data bits i).trans (Fin.ext h.symm)⟩
    · by_cases hn : j.val = n
      · exact ⟨phase bits, (placement_phase bits i).trans (Fin.ext hn.symm)⟩
      · let a := j.val - (n + 1)
        have ha : n + 1 + a = j.val := by omega
        have hj := j.isLt
        simp only [ambientWidth] at hj
        by_cases hc : a < 3 * (bits + 1) + 3
        · refine ⟨⟨a, by unfold width; omega⟩, Fin.ext ?_⟩
          change cvqcPrivate3_placeIndex bits i ⟨a, by unfold width; omega⟩ = j.val
          simp only [cvqcPrivate3_placeIndex, if_pos hc]
          exact ha
        · refine ⟨⟨a + 2, by unfold width; omega⟩, Fin.ext ?_⟩
          change cvqcPrivate3_placeIndex bits i ⟨a + 2, by unfold width; omega⟩ = j.val
          simp only [cvqcPrivate3_placeIndex, Fin.ext_iff, data_val, phase_val]
          split_ifs <;> omega

/-- The unused ambient wires are exactly the unacted-on original data wires. -/
def placementSpectators {n : ℕ} (bits : ℕ) (i : Fin n) :
    {j : Fin n // j ≠ i} ≃ {j : Fin (ambientWidth n bits) // j ∉ Set.range (placement bits i)} where
  toFun j := ⟨ambientData n bits j.val, by
    rw [mem_placementRange]
    exact fun h => h.elim (fun hEq => j.property (Fin.ext hEq)) (Nat.not_le_of_lt j.val.isLt)⟩
  invFun j := ⟨⟨j.val.val, by
    have h := j.property
    rw [mem_placementRange, not_or] at h
    exact Nat.lt_of_not_ge h.2⟩, by
    have h := j.property
    rw [mem_placementRange, not_or] at h
    exact fun he => h.1 (congrArg Fin.val he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Interpret the two logical input bits as the selected original data bit and the shared
phase bit, and keep every other original bit in its spectator coordinate. -/
def placementInput {n : ℕ} (bits : ℕ) (i : Fin n) :
    Qubits n × Bool ≃
      (Bool × Bool) × ({j : Fin (ambientWidth n bits) // j ∉ Set.range (placement bits i)} → Bool) :=
  ((Equiv.funSplitAt i Bool).prodCongr (Equiv.refl Bool)).trans
    ((Equiv.prodAssoc Bool _ Bool).trans
      ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm _ Bool)).trans
        ((Equiv.prodAssoc Bool Bool _).symm.trans
          ((Equiv.refl (Bool × Bool)).prodCongr ((placementSpectators bits i).arrowCongr (Equiv.refl Bool))))))

@[simp] theorem placementInput_logical {n : ℕ} (bits : ℕ) (i : Fin n) (x : Qubits n × Bool) :
    (placementInput bits i x).1 = (x.1 i, x.2) := rfl

@[simp] theorem placementInput_spectator {n : ℕ} (bits : ℕ) (i : Fin n) (x : Qubits n × Bool)
    (j : {j : Fin n // j ≠ i}) :
    (placementInput bits i x).2 (placementSpectators bits i j) = x.1 j.val := by
  change x.1 (((placementSpectators bits i).symm (placementSpectators bits i j)).val) = _
  rw [Equiv.symm_apply_apply]

/-- Initialize exactly the appended ambient workspace for a local T placement. -/
noncomputable def placedInitialization {n : ℕ} (bits : ℕ) (i : Fin n) :
    Matrix (Qubits (ambientWidth n bits)) (Qubits n × Bool) ℝ :=
  localMatrixBetweenWithSpectators (wireSubsetBasisEquiv (placement bits i)) (placementInput bits i)
    (initialization bits)

/-- The chosen realified T acts on its data and shared phase wires with identical spectators. -/
theorem realify_t_with_placement {n : ℕ} (bits : ℕ) (i : Fin n) :
    localMatrixWithSpectators (placementInput bits i) (realifyMatrix tMat) =
      realifyMatrix (instrMatrix (.t i)) := by
  classical
  ext x y
  change
    (Matrix.blockDiagonal (fun _ => realifyMatrix tMat)) (placementInput bits i x) (placementInput bits i y) = _
  rw [Matrix.blockDiagonal_apply, placementInput_logical, placementInput_logical]
  have he : (placementInput bits i x).2 = (placementInput bits i y).2 ↔
      (fun j : {j : Fin n // j ≠ i} => x.1 j.val) = (fun j => y.1 j.val) := by
    constructor
    · intro h
      funext j
      simpa only [placementInput_spectator] using congrFun h (placementSpectators bits i j)
    · intro h
      funext j
      obtain ⟨k, rfl⟩ := (placementSpectators bits i).surjective j
      simpa only [placementInput_spectator] using congrFun h k
  have hT : instrMatrix (.t i) x.1 y.1 =
      if (fun j : {j : Fin n // j ≠ i} => x.1 j.val) = (fun j => y.1 j.val) then tMat (x.1 i) (y.1 i) else 0 := by
    change (if y.1 = Function.update x.1 i (y.1 i) then tMat (x.1 i) (y.1 i) else 0) = _
    have hEq : y.1 = Function.update x.1 i (y.1 i) ↔
        (fun j : {j : Fin n // j ≠ i} => x.1 j.val) = (fun j => y.1 j.val) := by
      constructor
      · intro h
        funext j
        have hj := congrFun h j.val
        simpa only [Function.update_of_ne j.property] using hj.symm
      · intro h
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · rw [Function.update_of_ne hj]
          exact (congrFun h ⟨j, hj⟩).symm
    simp only [hEq]
  change _ = realifyMatrix (instrMatrix (.t i)) x y
  simp only [realifyMatrix, Matrix.of_apply, hT]
  by_cases h : (placementInput bits i x).2 = (placementInput bits i y).2
  · simp only [if_pos h, if_pos (he.mp h)]
  · have h' := fun h' => h (he.mpr h')
    simp only [if_neg h, if_neg h', Complex.zero_re, Complex.zero_im, neg_zero, ite_self]

private theorem cvqcPrivate3_ambientBlank_iff_placed {n : ℕ} (bits : ℕ) (i : Fin n)
    (x : Qubits (ambientWidth n bits)) :
    (∀ j ∈ ambientBlank n bits, x j = false) ↔
      ∀ j : Fin (width bits), j ≠ data bits → j ≠ phase bits → x (placement bits i j) = false := by
  constructor
  · exact fun h j hd hp => h _ ((placement_mem_ambientBlank bits i j).mpr ⟨hd, hp⟩)
  · intro h j hj
    have hj' : n < j.val := by simpa [ambientBlank] using hj
    obtain ⟨k, rfl⟩ := (mem_placementRange bits i j).mpr (.inr hj'.le)
    obtain ⟨hd, hp⟩ := (placement_mem_ambientBlank bits i k).mp hj
    exact h k hd hp

private theorem cvqcPrivate3_basis_zero_other (bits : ℕ) (d : Bool × Bool) (j : Fin (width bits))
    (hd : j ≠ data bits) (hp : j ≠ phase bits) :
    basis bits d (fun _ => false) j = false := by
  simp [basis, hd, hp]

private theorem cvqcPrivate3_placed_basis_eq {n : ℕ} (bits : ℕ) (i : Fin n) (x : Qubits (ambientWidth n bits))
    (d : Bool × Bool) :
    x ∘ placement bits i = basis bits d (fun _ => false) ↔
      (∀ j ∈ ambientBlank n bits, x j = false) ∧ d = (x (ambientData n bits i), x (ambientPhase n bits)) := by
  constructor
  · intro h
    refine ⟨(cvqcPrivate3_ambientBlank_iff_placed bits i x).mpr ?_, Prod.ext ?_ ?_⟩
    · intro j hd hp
      exact (congrFun h j).trans (cvqcPrivate3_basis_zero_other bits d j hd hp)
    · simpa only [Function.comp_apply, placement_data, basis_data] using (congrFun h (data bits)).symm
    · simpa only [Function.comp_apply, placement_phase, basis_phase] using (congrFun h (phase bits)).symm
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hd : j = data bits
    · subst j
      simp
    · by_cases hp : j = phase bits
      · subst j
        simp
      · rw [Function.comp_apply, (cvqcPrivate3_ambientBlank_iff_placed bits i x).mp h j hd hp,
          cvqcPrivate3_basis_zero_other bits _ j hd hp]

private theorem cvqcPrivate3_input_split_ambient {n : ℕ} (bits : ℕ) (i : Fin n)
    (x : Qubits (ambientWidth n bits)) :
    (placementInput bits i).symm
      ((x (ambientData n bits i), x (ambientPhase n bits)), (wireSubsetBasisEquiv (placement bits i) x).2) =
      (x ∘ ambientData n bits, x (ambientPhase n bits)) := by
  apply (placementInput bits i).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · funext j
    obtain ⟨k, rfl⟩ := (placementSpectators bits i).surjective j
    rw [placementInput_spectator]
    rfl

/-- The lifted workspace inclusion initializes every appended wire and retains the full
joint amplitude function of the unpadded data and phase wires. -/
theorem placedInitialization_mulVec {n : ℕ} (bits : ℕ) (i : Fin n)
    (v : Qubits n × Bool → ℝ) (x : Qubits (ambientWidth n bits)) :
    (placedInitialization bits i *ᵥ v) x =
      if ∀ j ∈ ambientBlank n bits, x j = false
      then v (x ∘ ambientData n bits, x (ambientPhase n bits)) else 0 := by
  let out := wireSubsetBasisEquiv (placement bits i)
  let inp := placementInput bits i
  let d₀ := (x (ambientData n bits i), x (ambientPhase n bits))
  have hInit (d : Bool × Bool) : initialization bits (out x).1 d =
      if (∀ j ∈ ambientBlank n bits, x j = false) ∧ d = d₀ then 1 else 0 := by
    rw [initialization_apply]
    exact if_congr (cvqcPrivate3_placed_basis_eq bits i x d) rfl rfl
  rw [placedInitialization, localMatrixBetweenWithSpectators_mulVec, Matrix.mulVec, dotProduct]
  change (∑ d, initialization bits (out x).1 d * v (inp.symm (d, (out x).2))) = _
  simp_rw [hInit]
  by_cases h : ∀ j ∈ ambientBlank n bits, x j = false
  · simp only [and_iff_right h, if_pos h, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact congrArg v (cvqcPrivate3_input_split_ambient bits i x)
  · have hNone (d : Bool × Bool) : ¬ ((∀ j ∈ ambientBlank n bits, x j = false) ∧ d = d₀) :=
      fun hd => h hd.1
    simp only [if_neg h, if_neg (hNone _), zero_mul, Finset.sum_const_zero]

theorem placedInitialization_realifyState {n : ℕ} (bits : ℕ) (i : Fin n) (ψ : QState n) :
    placedInitialization bits i *ᵥ realifyState ψ =
      rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ := by
  funext x
  rw [placedInitialization_mulVec]
  rfl

/-- Placing a local T word on a chosen data wire and the shared phase wire preserves its
initialized approximation error, even on an entangled input state. -/
theorem norm_placed_t_word_sub_le {n : ℕ} (bits : ℕ) (i : Fin n)
    (word : List (RealInstr (width bits))) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix word) (Matrix.toEuclideanLin (initialization bits) x) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) x)‖ ≤ ε * ‖x‖)
    (x : EuclideanSpace ℝ (Qubits n × Bool)) :
    ‖Matrix.toEuclideanLin (RealInstr.wordMatrix (word.map (RealInstr.embed (placement bits i))))
        (Matrix.toEuclideanLin (placedInitialization bits i) x) -
      Matrix.toEuclideanLin (placedInitialization bits i)
        (Matrix.toEuclideanLin (realifyMatrix (instrMatrix (.t i))) x)‖ ≤ ε * ‖x‖ := by
  rw [RealInstr.wordMatrix_embed, ← realify_t_with_placement bits i]
  exact norm_initialized_sub_withSpectators_le (wireSubsetBasisEquiv (placement bits i)) (placementInput bits i)
    (RealInstr.wordMatrix word) (initialization bits) (realifyMatrix tMat) ε hε hError x

/-- The placed T-gate bound in the amplitude representation used by the circuit runner. -/
theorem norm_rebitWithWorkspace_t_sub_le {n : ℕ} (bits : ℕ) (i : Fin n)
    (word : List (RealInstr (width bits))) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix word) (Matrix.toEuclideanLin (initialization bits) x) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) x)‖ ≤ ε * ‖x‖)
    (ψ : QState n) :
    let real := rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits)
    ‖(WithLp.toLp 2 (RealInstr.evalWord (word.map (RealInstr.embed (placement bits i))) (real ψ)) :
        EuclideanSpace ℝ (Qubits (ambientWidth n bits))) -
      WithLp.toLp 2 (real ((Instr.t i).apply ψ))‖ ≤
        ε * ‖(WithLp.toLp 2 (realifyState ψ) : EuclideanSpace ℝ (Qubits n × Bool))‖ := by
  have h := norm_placed_t_word_sub_le bits i word ε hε hError (WithLp.toLp 2 (realifyState ψ))
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, placedInitialization_realifyState,
    RealInstr.mulVec_wordMatrix, realifyMatrix_mulVec, instrMatrix_mulVec] using h

theorem placedInitialization_isometry {n : ℕ} (bits : ℕ) (i : Fin n) :
    (placedInitialization bits i)ᴴ * placedInitialization bits i = 1 := by
  rw [placedInitialization, localMatrixBetweenWithSpectators_adjoint, localMatrixBetweenWithSpectators_mul,
    initialization_isometry]
  exact localMatrixWithSpectators_one (placementInput bits i)

open scoped InnerProductSpace

theorem norm_placedInitialization_apply {n : ℕ} (bits : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Qubits n × Bool)) :
    ‖Matrix.toEuclideanLin (placedInitialization bits i) x‖ = ‖x‖ := by
  let J := placedInitialization bits i
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.ofLp_toLpLin]
  change (J *ᵥ x.ofLp) ⬝ᵥ (J *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
  rw [← Matrix.dotProduct_transpose_mulVec J x.ofLp (J *ᵥ x.ofLp),
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec,
    placedInitialization_isometry bits i, Matrix.one_mulVec]

/-- The padded rebit state has the same Euclidean norm as the unpadded rebit state. -/
theorem norm_rebitWithWorkspace_eq_norm_realifyState {n : ℕ} (bits : ℕ) (i : Fin n) (ψ : QState n) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ) :
      EuclideanSpace ℝ (Qubits (ambientWidth n bits)))‖ =
    ‖(WithLp.toLp 2 (realifyState ψ) : EuclideanSpace ℝ (Qubits n × Bool))‖ := by
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, placedInitialization_realifyState] using
    norm_placedInitialization_apply bits i (WithLp.toLp 2 (realifyState ψ))

theorem norm_sq_rebitWithWorkspace {n : ℕ} (bits : ℕ) (i : Fin n) (ψ : QState n) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ) :
      EuclideanSpace ℝ (Qubits (ambientWidth n bits)))‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [norm_rebitWithWorkspace_eq_norm_realifyState bits i, EuclideanSpace.real_norm_sq_eq]
  change (∑ p : Qubits n × Bool, (realifyState ψ p) ^ 2) = _
  rw [Fintype.sum_prod_type]
  simp only [realifyState_marginal]

end QSampVerif.RealCompilerLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCompilerReadout


set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity

/-- Extend an original data and phase assignment by zeros on every workspace wire. -/
def ambientBasis (n bits : ℕ) : (Qubits n × Bool) ↪ Qubits (ambientWidth n bits) where
  toFun p j := if h : j.val < n then p.1 ⟨j.val, h⟩ else if j.val = n then p.2 else false
  inj' := by
    intro p q h
    apply Prod.ext
    · funext j
      have hj := congrFun h (ambientData n bits j)
      change (if h : j.val < n then p.1 ⟨j.val, h⟩ else if j.val = n then p.2 else false) =
        (if h : j.val < n then q.1 ⟨j.val, h⟩ else if j.val = n then q.2 else false) at hj
      simpa only [dif_pos j.isLt] using hj
    · have hp := congrFun h (ambientPhase n bits)
      change (if h : n < n then p.1 ⟨n, h⟩ else if n = n then p.2 else false) =
        (if h : n < n then q.1 ⟨n, h⟩ else if n = n then q.2 else false) at hp
      simpa only [dif_neg (Nat.lt_irrefl n), if_true] using hp

@[simp] theorem ambientBasis_data {n bits : ℕ} (p : Qubits n × Bool) (i : Fin n) :
    ambientBasis n bits p (ambientData n bits i) = p.1 i := by
  simp [ambientBasis, i.isLt]

@[simp] theorem ambientBasis_phase {n bits : ℕ} (p : Qubits n × Bool) :
    ambientBasis n bits p (ambientPhase n bits) = p.2 := by
  simp [ambientBasis]

theorem ambientBasis_blank {n bits : ℕ} (p : Qubits n × Bool) (j : Fin (ambientWidth n bits))
    (hj : j ∈ ambientBlank n bits) : ambientBasis n bits p j = false := by
  have h : n < j.val := by simpa [ambientBlank] using hj
  simp [ambientBasis, Nat.not_lt_of_ge h.le, h.ne.symm]

private theorem cvqcPrivate4_ambientBasis_onto_clean {n bits : ℕ} (x : Qubits (ambientWidth n bits))
    (h : ∀ j ∈ ambientBlank n bits, x j = false) :
    ambientBasis n bits (x ∘ ambientData n bits, x (ambientPhase n bits)) = x := by
  funext j
  by_cases hd : j.val < n
  · have hj : j = ambientData n bits ⟨j.val, hd⟩ := Fin.ext rfl
    rw [hj, ambientBasis_data]
    rfl
  · by_cases hp : j.val = n
    · have hj : j = ambientPhase n bits := Fin.ext hp
      rw [hj, ambientBasis_phase]
    · have hj : j ∈ ambientBlank n bits := by simp [ambientBlank]; omega
      rw [ambientBasis_blank _ _ hj, h j hj]

private theorem cvqcPrivate4_sum_eq_sum_ambientBasis {n bits : ℕ} (f : Qubits (ambientWidth n bits) → ℝ)
    (hf : ∀ x, (¬ ∀ j ∈ ambientBlank n bits, x j = false) → f x = 0) :
    ∑ x, f x = ∑ p : Qubits n × Bool, f (ambientBasis n bits p) := by
  rw [← Finset.sum_map Finset.univ (ambientBasis n bits) f]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hf
  intro h
  apply hx
  exact Finset.mem_map.mpr ⟨(x ∘ ambientData n bits, x (ambientPhase n bits)), Finset.mem_univ _,
    cvqcPrivate4_ambientBasis_onto_clean x h⟩

@[simp] theorem rebitWithWorkspace_ambientBasis {n bits : ℕ} (ψ : QState n) (p : Qubits n × Bool) :
    rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ
      (ambientBasis n bits p) = realifyState ψ p := by
  unfold rebitWithWorkspace
  rw [if_pos (ambientBasis_blank p)]
  congr 1
  exact Prod.ext (funext (ambientBasis_data p)) (ambientBasis_phase p)

/-- Realifying the computational zero input initializes all wires, including the phase wire. -/
theorem rebitWithWorkspace_zeroState (n bits : ℕ) :
    rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) (zeroState n) =
      fun x => if x = (fun _ => false) then 1 else 0 := by
  funext x
  unfold rebitWithWorkspace
  rw [realifyState_zeroState]
  simp only [← ite_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨hClean, hData, hPhase⟩
    rw [← cvqcPrivate4_ambientBasis_onto_clean x hClean, hData, hPhase]
    funext j
    simp [ambientBasis]
  · rintro rfl
    exact ⟨fun _ _ => rfl, rfl, rfl⟩

/-- Padded realification preserves squared norm, including on a target with no data wires. -/
theorem norm_sq_ambientRebit {n : ℕ} (bits : ℕ) (ψ : QState n) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ) :
      EuclideanSpace ℝ (Qubits (ambientWidth n bits)))‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ x, (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ x) ^ 2) = _
  rw [cvqcPrivate4_sum_eq_sum_ambientBasis _ (fun x hx => by simp [rebitWithWorkspace, if_neg hx])]
  simp only [rebitWithWorkspace_ambientBasis]
  rw [Fintype.sum_prod_type]
  simp only [realifyState_marginal]

theorem norm_ambientRebit_zeroState (n bits : ℕ) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits)
      (zeroState n)) : EuclideanSpace ℝ (Qubits (ambientWidth n bits)))‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_ambientRebit]
  simp [zeroState, apply_ite]

theorem norm_ambientRebit_target (bits : ℕ) (C : TargetCircuit) :
    ‖(WithLp.toLp 2 (rebitWithWorkspace (ambientData C.n bits) (ambientPhase C.n bits) (ambientBlank C.n bits)
      (runLayered C.circ (zeroState C.n))) : EuclideanSpace ℝ (Qubits (ambientWidth C.n bits)))‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_ambientRebit, runLayered_preserves_born_weight]
  simp [zeroState, apply_ite]

/-- Read the requested original wires from the padded compiler, omitting all auxiliary wires. -/
def ambientReadout (bits : ℕ) (C : TargetCircuit) (x : Qubits (ambientWidth C.n bits)) : Option Str :=
  some (List.ofFn fun j => x (ambientData C.n bits (C.outW.get j)))

/-- The ideal padded real state has exactly the encoded target output law. -/
theorem realBornReadout_ambient_reference (bits : ℕ) (C : TargetCircuit) :
    realBornReadout
      (WithLp.toLp 2 (rebitWithWorkspace (ambientData C.n bits) (ambientPhase C.n bits)
        (ambientBlank C.n bits) (runLayered C.circ (zeroState C.n))) :
        EuclideanSpace ℝ (Qubits (ambientWidth C.n bits))) (ambientReadout bits C) =
      C.pushSome := by
  let ψ := runLayered C.circ (zeroState C.n)
  let v := rebitWithWorkspace (ambientData C.n bits) (ambientPhase C.n bits) (ambientBlank C.n bits) ψ
  funext z
  have hSum :
      (∑ x, if ambientReadout bits C x = z then (v x) ^ 2 else 0) =
        ∑ x : Qubits C.n, if some (List.ofFn fun j => x (C.outW.get j)) = z then ‖ψ x‖ ^ 2 else 0 := by
    rw [cvqcPrivate4_sum_eq_sum_ambientBasis _ (fun x hx => by simp [v, rebitWithWorkspace, if_neg hx])]
    simp only [ambientReadout, ambientBasis_data, v, rebitWithWorkspace_ambientBasis]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : some (List.ofFn fun j => x (C.outW.get j)) = z
    · simpa only [if_pos hx] using realifyState_marginal ψ x
    · simp only [if_neg hx, Finset.sum_const_zero]
  change (∑ x, if ambientReadout bits C x = z then (v x) ^ 2 else 0) = C.pushSome z
  rw [hSum]
  cases z with
  | none => simp [TargetCircuit.pushSome]
  | some s =>
    simp only [TargetCircuit.pushSome, Option.some.injEq]
    by_cases hs : ∃ y : Qubits C.outW.length, List.ofFn y = s
    · obtain ⟨y, rfl⟩ := hs
      simp only [List.ofFn_inj, Fintype.sum_ite_eq', TargetCircuit.outputDist]
      congr 1
      funext x
      simp only [funext_iff, ψ]
    · push Not at hs
      simp only [if_neg (hs _), Finset.sum_const_zero]

end QSampVerif.RealCompilerLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackNativeStep


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire)

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

/-- Number of input bits in each local transition table. This only depends on the
finite stack machine, independently of its runtime or register capacity. -/
abbrev lookupArity (M : Λ → Stmt Γ Λ σ) : ℕ :=
  fieldCount Γ Λ σ (3 * maxReadDepth M + 1)

/-- A native transition retains the old configuration, writes the new one, and
reuses a finite routing workspace. -/
abbrev nativeStepWidth (M : Λ → Stmt Γ Λ σ) (cap : ℕ) : ℕ :=
  let n := fieldCount Γ Λ σ cap
  n + NativeProgramInterpreter.width n n (lookupArity M)

def nativeStepLayout (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    NativeRoutedLookup.Layout (nativeStepWidth M cap) (fieldCount Γ Λ σ cap)
      (fieldCount Γ Λ σ cap) (lookupArity M) :=
  NativeRoutedLookup.onBanks (bitRoute M cap)

/-- The result wire order is the same as the source configuration's wire order. -/
def nativeStepResult (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    Fin (fieldCount Γ Λ σ cap) ↪ Fin (nativeStepWidth M cap) :=
  NativeRoutedLookup.dataWire (nativeStepLayout M cap)

/-- Actual Clifford+T transition circuit for the chosen capacity. -/
def nativeStep (M : Λ → Stmt Γ Λ σ) (cap : ℕ) : Layered (nativeStepWidth M cap) :=
  NativeRoutedLookup.circuit (nativeStepLayout M cap) (bitTable M cap)

omit [DecidableEq K] in
private theorem cvqcPrivate5_nativeStep_record {cap : ℕ} (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap)
    (x : Qubits (nativeStepWidth M cap))
    (hInput : ∀ i, x ((nativeStepLayout M cap).gather.input i) = pack R i)
    (hRecord : ∀ i j, x ((nativeStepLayout M cap).lookup
      (recordWire (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) (lookupArity M) i j)) = false)
    (i : Fin (fieldCount Γ Λ σ cap)) :
    NativeRoutedLookup.record (nativeStepLayout M cap) x i =
        fun j => ((bitRoute M cap i j).map (pack R)).getD false := by
  have hWire : x ∘ (nativeStepLayout M cap).gather.input = pack R := funext hInput
  funext j
  have h := NativeRoutedLookup.onBanks_record (bitRoute M cap) x hRecord i j
  change _ = ((bitRoute M cap i j).map (x ∘ (nativeStepLayout M cap).gather.input)).getD false at h
  rw [hWire] at h
  exact h

/-- On an encoded source configuration, the fixed circuit XORs its exact next
configuration into the result register. Scratch and source values are preserved. -/
theorem run_nativeStep {cap : ℕ} (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap)
    (ψ : QState (nativeStepWidth M cap))
    (hψ : ∀ x, NativeRoutedLookup.dirty (nativeStepLayout M cap) x → ψ x = 0)
    (x : Qubits (nativeStepWidth M cap))
    (hx : ¬NativeRoutedLookup.dirty (nativeStepLayout M cap) x)
    (hInput : ∀ i, x ((nativeStepLayout M cap).gather.input i) = pack R i)
    (hRecord : ∀ i j, x ((nativeStepLayout M cap).lookup
      (recordWire (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) (lookupArity M) i j)) = false) :
    runLayered (nativeStep M cap) ψ x = ψ (Steane.replaceBits (nativeStepResult M cap) x
      (fun i => xor (x (nativeStepResult M cap i)) (pack (stepRegisters M R) i))) := by
  have h := NativeRoutedLookup.run_circuit (nativeStepLayout M cap) (bitTable M cap) ψ hψ x hx
  simpa only [cvqcPrivate5_nativeStep_record M R x hInput hRecord, bitTable_correct, nativeStepResult, nativeStep] using h

/-- Applied to a basis configuration with fresh workspace, the transition writes
the next configuration in its original one-hot order. -/
theorem run_nativeStep_basis {cap : ℕ} (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap)
    (x : Qubits (nativeStepWidth M cap))
    (hx : ¬NativeRoutedLookup.dirty (nativeStepLayout M cap) x)
    (hInput : ∀ i, x ((nativeStepLayout M cap).gather.input i) = pack R i)
    (hRecord : ∀ i j, x ((nativeStepLayout M cap).lookup
      (recordWire (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) (lookupArity M) i j)) = false)
    (hZero : ∀ i, x (nativeStepResult M cap i) = false) :
    runLayered (nativeStep M cap) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (nativeStepResult M cap) x (pack (stepRegisters M R))) := by
  have h := NativeRoutedLookup.run_basis (nativeStepLayout M cap) (bitTable M cap) x hx
  change runLayered (nativeStep M cap) (basisAmplitudes x) =
    basisAmplitudes (Steane.replaceBits (nativeStepResult M cap) x (fun i =>
      xor (x (nativeStepResult M cap i))
        (bitTable M cap i (NativeRoutedLookup.record (nativeStepLayout M cap) x i)))) at h
  simpa only [cvqcPrivate5_nativeStep_record M R x hInput hRecord, bitTable_correct, hZero, Bool.false_xor] using h

theorem nativeStep_clean (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (ψ : QState (nativeStepWidth M cap))
    (hψ : ∀ x, NativeRoutedLookup.dirty (nativeStepLayout M cap) x → ψ x = 0)
    (x : Qubits (nativeStepWidth M cap))
    (hx : NativeRoutedLookup.dirty (nativeStepLayout M cap) x) :
    runLayered (nativeStep M cap) ψ x = 0 :=
  NativeRoutedLookup.circuit_clean _ _ ψ hψ x hx

theorem nativeStep_valid (M : Λ → Stmt Γ Λ σ) (cap : ℕ) : ∀ l ∈ nativeStep M cap, LayerOk l :=
  NativeRoutedLookup.circuit_valid _ _

/-- An actual one-step circuit has a linear number of gates in the register
capacity, with coefficients determined by the machine. -/
theorem nativeStep_numInstr_le (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    numInstr (nativeStep M cap) ≤
      (Fintype.card Λ + Fintype.card σ + cap * ∑ k, Fintype.card (Γ k)) *
        (2 * lookupArity M + 2 ^ lookupArity M *
          (2 * (2 + 35 * (126 * (lookupArity M + 1) + 92)) + 75)) := by
  rw [← fieldCount_eq (Γ := Γ) (Λ := Λ) (σ := σ)]
  have h := NativeRoutedLookup.circuit_numInstr_le (nativeStepLayout M cap) (bitTable M cap)
  refine h.trans_eq ?_
  ring

end

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackNativeIteration


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 QAlgorithms QAlgorithms.Complexity

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

/-- Include one fresh workspace per transition and a final ordered result bank.
Each transition starts with zero-initialized output and scratch. -/
abbrev historyWidth (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) :=
  (t + 1) * nativeStepWidth M cap

def historyBox (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin (t + 1)) :
    Fin (nativeStepWidth M cap) ↪ Fin (historyWidth M cap t) where
  toFun j := finProdFinEquiv (i, j)
  inj' _ _ h := congrArg Prod.snd (finProdFinEquiv.injective h)

omit [DecidableEq K] in
private theorem cvqcPrivate6_historyBox_disjoint (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) {i j : Fin (t + 1)} (h : i ≠ j)
    (a b : Fin (nativeStepWidth M cap)) :
    historyBox M cap t i a ≠ historyBox M cap t j b := by
  intro he
  exact h (congrArg Prod.fst (finProdFinEquiv.injective he))

/-- Input and final result registers use the same order within their boxes. -/
def historySource (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin (t + 1)) :
    Fin (fieldCount Γ Λ σ cap) ↪ Fin (historyWidth M cap t) :=
  (nativeStepLayout M cap).gather.input.trans (historyBox M cap t i)

def advanceGather (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t) :
    NativeWireGather.Layout (historyWidth M cap t) (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) where
  input := (nativeStepResult M cap).trans (historyBox M cap t i.castSucc)
  output := historySource M cap t i.succ
  route := some
  disjoint a b := cvqcPrivate6_historyBox_disjoint M cap t (by
    intro h
    have he := congrArg Fin.val h
    change i.val = i.val + 1 at he
    omega) _ _

def historyStage (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t) : Layered (historyWidth M cap t) :=
  Steane.embedCircuit (historyBox M cap t i.castSucc) (nativeStep M cap) ++
    NativeWireGather.circuit (advanceGather M cap t i)

private def cvqcPrivate6_historyPrefix (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) : (k : ℕ) → k ≤ t → Layered (historyWidth M cap t)
  | 0, _ => []
  | k + 1, h => cvqcPrivate6_historyPrefix M cap t k (by omega) ++ historyStage M cap t ⟨k, h⟩

/-- A fixed Clifford+T circuit for a bounded number of classical stack transitions. -/
def historyCircuit (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) : Layered (historyWidth M cap t) :=
  cvqcPrivate6_historyPrefix M cap t t le_rfl

/-- The native history is the ordered concatenation of its time slots. -/
theorem historyCircuit_eq_stages (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) :
    historyCircuit M cap t = (List.finRange t).flatMap (historyStage M cap t) := by
  have h (k : ℕ) (hk : k ≤ t) :
      cvqcPrivate6_historyPrefix M cap t k hk =
        (List.finRange k).flatMap (fun i => historyStage M cap t (i.castLE hk)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [cvqcPrivate6_historyPrefix, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
      rfl
  exact h t le_rfl

/-- At an iteration position, the current source contains the configuration and
its output/scratch and all later boxes remain fresh. -/
structure HistoryReady (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin (t + 1))
    (R : Registers Γ Λ σ cap) (x : Qubits (historyWidth M cap t)) : Prop where
  source : ∀ j, x (historySource M cap t i j) = pack R j
  scratch : ∀ w, (¬∃ j, (nativeStepLayout M cap).gather.input j = w) →
    x (historyBox M cap t i w) = false
  later : ∀ j : Fin (t + 1), i.val < j.val → ∀ w, x (historyBox M cap t j w) = false

omit [DecidableEq K] in
private theorem cvqcPrivate6_lookup_off_source (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (w : Fin (NativeProgramInterpreter.width (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) (lookupArity M))) :
    ¬∃ j, (nativeStepLayout M cap).gather.input j = (nativeStepLayout M cap).lookup w := by
  rintro ⟨j, hj⟩
  have he := congrArg Fin.val hj
  change j.val = fieldCount Γ Λ σ cap + w.val at he
  have hBound := j.isLt
  omega

private theorem cvqcPrivate6_runLayered_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private theorem cvqcPrivate6_historyStage_correct (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t)
    (R : Registers Γ Λ σ cap) (x : Qubits (historyWidth M cap t))
    (h : HistoryReady M cap t i.castSucc R x) :
    ∃ y, runLayered (historyStage M cap t i) (basisAmplitudes x) = basisAmplitudes y ∧
      HistoryReady M cap t i.succ (stepRegisters M R) y := by
  let cur := historyBox M cap t i.castSucc
  let old := x ∘ cur
  let next := stepRegisters M R
  let localNext := Steane.replaceBits (nativeStepResult M cap) old (pack next)
  let mid := Steane.replaceBits cur x localNext
  let move := advanceGather M cap t i
  let final := NativeWireGather.gatherBasis move mid
  have hLookup (w : Fin (NativeProgramInterpreter.width (fieldCount Γ Λ σ cap)
      (fieldCount Γ Λ σ cap) (lookupArity M))) :
      old ((nativeStepLayout M cap).lookup w) = false :=
    h.scratch _ (cvqcPrivate6_lookup_off_source M cap w)
  have hClean : ¬NativeRoutedLookup.dirty (nativeStepLayout M cap) old := by
    simp [NativeRoutedLookup.dirty, NativeProgramInterpreter.dirty, hLookup]
  have hLocal : runLayered (nativeStep M cap) (basisAmplitudes old) = basisAmplitudes localNext :=
    run_nativeStep_basis M R old hClean h.source (fun _ _ => hLookup _) (fun _ => hLookup _)
  have hLater (j : Fin (t + 1)) (hj : i.val < j.val) (w : Fin (nativeStepWidth M cap)) :
      mid (historyBox M cap t j w) = false := by
    have hne : i.castSucc ≠ j := fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)
    change Steane.replaceBits cur x localNext (historyBox M cap t j w) = _
    rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨a, ha⟩ => cvqcPrivate6_historyBox_disjoint M cap t hne a w ha)]
    exact h.later j hj w
  have hResult (j : Fin (fieldCount Γ Λ σ cap)) : mid (move.input j) = pack next j := by
    change Steane.replaceBits cur x localNext (cur (nativeStepResult M cap j)) = _
    rw [Steane.replaceBits_inside]
    exact Steane.replaceBits_inside _ _ _ j
  refine ⟨final, ?_, ?_⟩
  · rw [historyStage, cvqcPrivate6_runLayered_append]
    have hEmbed := Steane.runEmbedded_basis cur (nativeStep M cap) x localNext hLocal
    change runLayered (NativeWireGather.circuit move)
      (runLayered (Steane.embedCircuit cur (nativeStep M cap)) (basisAmplitudes x)) = _
    rw [hEmbed]
    exact NativeWireGather.run_basis move mid
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      change NativeWireGather.gatherBasis move mid (move.output j) = pack next j
      rw [NativeWireGather.gatherBasis_output]
      have hZero : mid (move.output j) = false := hLater i.succ i.val.lt_succ_self _
      have hGather : NativeWireGather.gathered move mid j = mid (move.input j) := rfl
      rw [hZero, Bool.false_xor, hGather, hResult]
    · intro w hw
      change NativeWireGather.gatherBasis move mid (historyBox M cap t i.succ w) = _
      rw [NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨j, hj⟩ =>
        hw ⟨j, (historyBox M cap t i.succ).injective hj⟩)]
      exact hLater i.succ i.val.lt_succ_self w
    · intro j hj w
      have hne : i.succ ≠ j := fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)
      change NativeWireGather.gatherBasis move mid (historyBox M cap t j w) = _
      rw [NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨k, hk⟩ =>
        cvqcPrivate6_historyBox_disjoint M cap t hne _ _ hk)]
      exact hLater j (Nat.lt_trans i.val.lt_succ_self hj) w

private theorem cvqcPrivate6_historyPrefix_correct (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (k : ℕ) (hk : k ≤ t)
    (R : Registers Γ Λ σ cap) (x : Qubits (historyWidth M cap t)) (h : HistoryReady M cap t 0 R x) :
    ∃ y, runLayered (cvqcPrivate6_historyPrefix M cap t k hk) (basisAmplitudes x) = basisAmplitudes y ∧
      HistoryReady M cap t ⟨k, by omega⟩ ((stepRegisters M)^[k] R) y := by
  induction k with
  | zero => exact ⟨x, rfl, h⟩
  | succ k ih =>
    have hLess : k ≤ t := by omega
    obtain ⟨mid, hMidRun, hMid⟩ := ih hLess
    obtain ⟨final, hRun, hFinal⟩ := cvqcPrivate6_historyStage_correct M cap t ⟨k, hk⟩ _ mid hMid
    refine ⟨final, ?_, ?_⟩
    · rw [cvqcPrivate6_historyPrefix, cvqcPrivate6_runLayered_append, hMidRun]
      exact hRun
    · rw [Function.iterate_succ_apply']
      exact hFinal

/-- The fixed native circuit computes a bounded number of stack-machine
transitions and leaves their result in the final box's ordered source bank. -/
theorem historyCircuit_correct (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (R : Registers Γ Λ σ cap)
    (x : Qubits (historyWidth M cap t)) (h : HistoryReady M cap t 0 R x) :
    ∃ y, runLayered (historyCircuit M cap t) (basisAmplitudes x) = basisAmplitudes y ∧
      ∀ j, y (historySource M cap t (Fin.last t) j) = pack ((stepRegisters M)^[t] R) j := by
  obtain ⟨y, hy, hr⟩ := cvqcPrivate6_historyPrefix_correct M cap t t le_rfl R x h
  exact ⟨y, hy, hr.source⟩

/-- The canonical basis input installs only the initial stack configuration. -/
def historyInput (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (R : Registers Γ Λ σ cap) :
    Qubits (historyWidth M cap t) :=
  Steane.replaceBits (historySource M cap t 0) (fun _ => false) (pack R)

omit [DecidableEq K] in
theorem historyInput_ready (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (R : Registers Γ Λ σ cap) :
    HistoryReady M cap t 0 R (historyInput M cap t R) where
  source j := Steane.replaceBits_inside _ _ _ j
  scratch w hw := Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ =>
    hw ⟨j, (historyBox M cap t 0).injective hj⟩)
  later i hi w := Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => by
    have hne : (0 : Fin (t + 1)) ≠ i := fun he => (Nat.ne_of_lt hi) (congrArg Fin.val he)
    exact cvqcPrivate6_historyBox_disjoint M cap t hne _ w hj)

private theorem cvqcPrivate6_numInstr_append {n : ℕ} (c d : Layered n) : numInstr (c ++ d) = numInstr c + numInstr d := by
  simp [numInstr]


private theorem cvqcPrivate6_historyStage_numInstr_le (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t) :
    numInstr (historyStage M cap t i) ≤ numInstr (nativeStep M cap) + fieldCount Γ Λ σ cap := by
  simp only [historyStage, cvqcPrivate6_numInstr_append, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_left (NativeWireGather.circuit_numInstr_le (advanceGather M cap t i)) _

/-- Runtime and capacity bounds for the stack machine yield polynomial circuit size. -/
theorem historyCircuit_numInstr_le (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) :
    numInstr (historyCircuit M cap t) ≤ t * (numInstr (nativeStep M cap) + fieldCount Γ Λ σ cap) := by
  have hPrefix (k : ℕ) (hk : k ≤ t) :
      numInstr (cvqcPrivate6_historyPrefix M cap t k hk) ≤ k * (numInstr (nativeStep M cap) + fieldCount Γ Λ σ cap) := by
    induction k with
    | zero => simp [cvqcPrivate6_historyPrefix, numInstr]
    | succ k ih =>
      rw [cvqcPrivate6_historyPrefix, cvqcPrivate6_numInstr_append, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (cvqcPrivate6_historyStage_numInstr_le M cap t ⟨k, hk⟩)
  exact hPrefix t le_rfl

theorem historyCircuit_valid (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) :
    ∀ l ∈ historyCircuit M cap t, LayerOk l := by
  have hPrefix (k : ℕ) (hk : k ≤ t) : ∀ l ∈ cvqcPrivate6_historyPrefix M cap t k hk, LayerOk l := by
    induction k with
    | zero => simp [cvqcPrivate6_historyPrefix]
    | succ k ih =>
      intro l hl
      simp only [cvqcPrivate6_historyPrefix, historyStage, List.mem_append] at hl
      rcases hl with hl | hl | hl
      · exact ih (by omega) l hl
      · exact NativeRoutedLookup.embedCircuit_valid _ _ (nativeStep_valid M cap) l hl
      · exact NativeWireGather.circuit_valid _ l hl
  exact hPrefix t le_rfl


section Witness

open Turing
open E261Clock (pushMax)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- When the time and register bounds cover the input, the concrete native
circuit for a TM2 witness ends with the witness's exact halting configuration. -/
theorem historyCircuit_witness {f : List Bool → List Bool}
    (A : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    [∀ k, Fintype (A.tm.Γ k)]
    (w : List Bool) (t cap : ℕ) (hTime : A.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax A.tm.m ≤ cap) :
    let R : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
      writeRegisters (initList A.tm (w.map A.inputAlphabet.invFun))
    let H : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
      writeRegisters (haltList A.tm ((f w).map A.outputAlphabet.invFun))
    ∃ y, runLayered (historyCircuit A.tm.m cap t) (basisAmplitudes (historyInput A.tm.m cap t R)) =
      basisAmplitudes y ∧ ∀ j, y (historySource A.tm.m cap t (Fin.last t) j) = pack H j := by
  let R : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
    writeRegisters (initList A.tm (w.map A.inputAlphabet.invFun))
  let H : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
    writeRegisters (haltList A.tm ((f w).map A.outputAlphabet.invFun))
  have hExec : (stepRegisters A.tm.m)^[t] R = H := run_witness A w t cap hTime hCap
  have h := historyCircuit_correct A.tm.m cap t R (historyInput A.tm.m cap t R) (historyInput_ready _ _ _ _)
  rwa [hExec] at h

end Witness

end

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackPaddedIO


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open QAlgorithms QAlgorithms.Complexity Turing
open scoped Classical

noncomputable section

private theorem cvqcPrivate7_padEnc_present (w : Str) (i : ℕ) :
    (padEnc w)[2 * i]? = w[i]?.map (fun _ => true) := by
  induction w generalizing i with
  | nil => simp [padEnc]
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (true :: b :: padEnc w)[2 * (i + 1)]? = (b :: w)[i + 1]?.map (fun _ => true)
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, ih]

private theorem cvqcPrivate7_padEnc_value (w : Str) (i : ℕ) : (padEnc w)[2 * i + 1]? = w[i]? := by
  induction w generalizing i with
  | nil => simp [padEnc]
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (true :: b :: padEnc w)[2 * (i + 1) + 1]? = (b :: w)[i + 1]?
      rw [show 2 * (i + 1) + 1 = ((2 * i + 1) + 1) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, ih]

/-- The verifier's message bits in a fixed-sized bank, with zero fill past the
end of the self-identifying presence/value pairs. -/
def paddedBank (cap : ℕ) (w : Str) : Qubits (2 * cap) := fun i => (padEnc w).getD i.val false

private def cvqcPrivate7_pairWire {cap : ℕ} (pos : Fin cap) (bit : Fin 2) : Fin (2 * cap) :=
  ⟨2 * pos.val + bit.val, by have hp := pos.isLt; have hb := bit.isLt; omega⟩

private theorem cvqcPrivate7_paddedBank_present {cap : ℕ} (w : Str) (i : Fin cap) :
    paddedBank cap w (cvqcPrivate7_pairWire i 0) = (w[i.val]?).isSome := by
  change (padEnc w).getD (2 * i.val) false = _
  rw [List.getD_eq_getElem?_getD, cvqcPrivate7_padEnc_present]
  cases w[i.val]? <;> rfl

private theorem cvqcPrivate7_paddedBank_value {cap : ℕ} (w : Str) (i : Fin cap) :
    paddedBank cap w (cvqcPrivate7_pairWire i 1) = (w[i.val]?).getD false := by
  change (padEnc w).getD (2 * i.val + 1) false = _
  rw [List.getD_eq_getElem?_getD, cvqcPrivate7_padEnc_value]

/-- The ordered value wires of the presence/value input format. -/
def payloadWire (cap : ℕ) : Fin cap ↪ Fin (2 * cap) where
  toFun i := cvqcPrivate7_pairWire i 1
  inj' i j h := by
    have he := congrArg Fin.val h
    change 2 * i.val + 1 = 2 * j.val + 1 at he
    exact Fin.ext (by omega)

theorem paddedBank_payload (cap : ℕ) (w : Str) (i : Fin cap) :
    paddedBank cap w (payloadWire cap i) = w.getD i.val false := by
  rw [List.getD_eq_getElem?_getD]
  exact cvqcPrivate7_paddedBank_value w i

/-- Test whether a position is present in a zero-filled input bank. -/
def presenceWire (cap : ℕ) (i : Fin cap) : Fin (2 * cap) := cvqcPrivate7_pairWire i 0

theorem paddedBank_presence (cap : ℕ) (w : Str) (i : Fin cap) :
    paddedBank cap w (presenceWire cap i) = decide (i.val < w.length) := by
  rw [presenceWire, cvqcPrivate7_paddedBank_present]
  by_cases hi : i.val < w.length
  · simp [hi]
  · simp [hi]

/-- Decode the presence/value pairs of a fixed bank in their original order. -/
def unpadBank {cap : ℕ} (x : Qubits (2 * cap)) : Str :=
  (List.finRange cap).filterMap (fun i => if x (cvqcPrivate7_pairWire i 0) then some (x (cvqcPrivate7_pairWire i 1)) else none)

theorem unpadBank_paddedBank (cap : ℕ) (w : Str) : unpadBank (paddedBank cap w) = w.take cap := by
  unfold unpadBank
  have hPairs : (List.finRange cap).filterMap
      (fun i => if paddedBank cap w (cvqcPrivate7_pairWire i 0) then some (paddedBank cap w (cvqcPrivate7_pairWire i 1)) else none) =
      (List.finRange cap).filterMap (fun i => w[i.val]?) := by
    apply List.filterMap_congr
    intro i _
    rw [cvqcPrivate7_paddedBank_present, cvqcPrivate7_paddedBank_value]
    cases w[i.val]? <;> rfl
  rw [hPairs]
  clear hPairs
  induction cap generalizing w with
  | zero => rfl
  | succ cap ih =>
    cases w with
    | nil => simp
    | cons b w =>
      simp [List.finRange_succ, List.filterMap_map, ih]

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

section Codec

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

private abbrev cvqcPrivate7_count (cap : ℕ) := fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap

def inputRegisters (cap : ℕ) (w : Str) : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
  writeRegisters (initList A.tm (w.map A.inputAlphabet.invFun))

def outputRegisters (cap : ℕ) (w : Str) : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
  writeRegisters (haltList A.tm (w.map A.outputAlphabet.invFun))

/-- The input conversion reads only the presence and value of one message bit
for each stack field. The initial label and state are constants. -/
def inputRoute (cap : ℕ) (o : Fin (cvqcPrivate7_count A cap)) (b : Fin 2) : Option (Fin (2 * cap)) :=
  match (fieldIndex cap).symm o with
  | .inr (.inr ⟨_, i, _⟩) => some (cvqcPrivate7_pairWire i b)
  | _ => none

/-- Convert a presence/value pair to the corresponding one-hot input symbol. -/
def inputTable (cap : ℕ) (o : Fin (cvqcPrivate7_count A cap)) (bits : Fin 2 → Bool) : Bool :=
  match (fieldIndex cap).symm o with
  | .inl l => decide (some A.tm.main = some l)
  | .inr (.inl s) => decide (some A.tm.initialState = some s)
  | .inr (.inr ⟨k, _, a⟩) =>
    if h : k = A.tm.k₀ then bits 0 && (bits 1 == A.inputAlphabet (h ▸ a)) else false

private theorem cvqcPrivate7_init_stack (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    (initList tm w).stk tm.k₀ = w := by
  simp [initList]

private theorem cvqcPrivate7_halt_stack (tm : FinTM2) (w : List (tm.Γ tm.k₁)) :
    (haltList tm w).stk tm.k₁ = w := by
  simp [haltList]

theorem inputTable_correct (cap : ℕ) (w : Str) (o : Fin (cvqcPrivate7_count A cap)) :
    inputTable A cap o (fun b => ((inputRoute A cap o b).map (paddedBank cap w)).getD false) =
      pack (inputRegisters A cap w) o := by
  unfold inputTable inputRoute pack
  rcases ho : (fieldIndex cap).symm o with l | (s | ⟨k, i, a⟩)
  · simp only [Function.comp_apply, ho]
    rfl
  · simp only [Function.comp_apply, ho]
    rfl
  · simp only [Function.comp_apply, ho, Option.map_some, Option.getD_some]
    by_cases hk : k = A.tm.k₀
    · subst k
      rw [dif_pos rfl, cvqcPrivate7_paddedBank_present, cvqcPrivate7_paddedBank_value]
      change (w[i.val]?.isSome && ((w[i.val]?.getD false) == A.inputAlphabet a)) =
        decide (((initList A.tm (w.map A.inputAlphabet.invFun)).stk A.tm.k₀)[i.val]? = some a)
      rw [cvqcPrivate7_init_stack, List.getElem?_map]
      cases h : w[i.val]? with
      | none => simp
      | some b =>
        have he : A.inputAlphabet.symm b = a ↔ b = A.inputAlphabet a := by
          constructor
          · intro hb
            rw [← hb, Equiv.apply_symm_apply]
          · intro hb
            rw [hb, Equiv.symm_apply_apply]
        simp [Equiv.invFun_as_coe, he, Bool.beq_eq_decide_eq]
    · simp [hk, fieldBit, inputRegisters, writeRegisters, writeBank, initList]

private def cvqcPrivate7_pairCell {cap : ℕ} (i : Fin (2 * cap)) : Fin cap := ⟨i.val / 2, by have hi := i.isLt; omega⟩

/-- Read the two stack symbols that correspond to the output values zero and one. -/
def outputRoute (cap : ℕ) (o : Fin (2 * cap)) (b : Fin 2) : Option (Fin (cvqcPrivate7_count A cap)) :=
  some (fieldIndex cap (.inr (.inr ⟨A.tm.k₁, cvqcPrivate7_pairCell o, A.outputAlphabet.symm (decide (b = 1))⟩)))

/-- An occupied output cell emits the presence marker and its original value. -/
def outputTable (cap : ℕ) (o : Fin (2 * cap)) (bits : Fin 2 → Bool) : Bool :=
  if o.val % 2 = 0 then bits 0 || bits 1 else bits 1

theorem outputTable_correct (cap : ℕ) (w : Str) (o : Fin (2 * cap)) :
    outputTable cap o (fun b => ((outputRoute A cap o b).map (pack (outputRegisters A cap w))).getD false) =
      paddedBank cap w o := by
  let i := cvqcPrivate7_pairCell o
  have hBit (b : Fin 2) :
      ((outputRoute A cap o b).map (pack (outputRegisters A cap w))).getD false = decide (w[i.val]? = some (decide (b = 1))) := by
    simp only [outputRoute, Option.map_some, Option.getD_some, pack, Function.comp_apply, Equiv.symm_apply_apply, fieldBit]
    change decide (((haltList A.tm (w.map A.outputAlphabet.invFun)).stk A.tm.k₁)[i.val]? =
      some (A.outputAlphabet.symm (decide (b = 1)))) = _
    rw [cvqcPrivate7_halt_stack, List.getElem?_map]
    cases h : w[i.val]? with
    | none => rfl
    | some z => simp [Equiv.invFun_as_coe, Option.some.injEq]
  simp only [outputTable, hBit]
  by_cases hp : o.val % 2 = 0
  · have he : o = cvqcPrivate7_pairWire i 0 := Fin.ext (by change o.val = 2 * (o.val / 2) + 0; omega)
    rw [if_pos hp, he, cvqcPrivate7_paddedBank_present]
    cases h : w[i.val]? with
    | none => simp
    | some b => cases b <;> simp
  · have he : o = cvqcPrivate7_pairWire i 1 := Fin.ext (by change o.val = 2 * (o.val / 2) + 1; omega)
    rw [if_neg hp, he, cvqcPrivate7_paddedBank_value]
    cases h : w[i.val]? with
    | none => simp
    | some b => cases b <;> simp

private theorem cvqcPrivate7_run_fresh_lookup {inputs outputs bits : ℕ}
    (route : Fin outputs → Fin bits → Option (Fin inputs)) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits (inputs + NativeProgramInterpreter.width outputs outputs bits))
    (hFresh : ∀ j, x ((NativeRoutedLookup.onBanks route).lookup j) = false) :
    runLayered (NativeRoutedLookup.circuit (NativeRoutedLookup.onBanks route) f) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (NativeRoutedLookup.onBanks route)) x
        (fun i => f i (fun j => ((route i j).map (x ∘ (Fin.castAddEmb _))).getD false))) := by
  have hClean : ¬NativeRoutedLookup.dirty (NativeRoutedLookup.onBanks route) x := by
    simp [NativeRoutedLookup.dirty, NativeProgramInterpreter.dirty, hFresh]
  have hResult (i : Fin outputs) : x (NativeRoutedLookup.dataWire (NativeRoutedLookup.onBanks route) i) = false :=
    hFresh _
  have hRecord (i : Fin outputs) : NativeRoutedLookup.record (NativeRoutedLookup.onBanks route) x i =
      fun j => ((route i j).map (x ∘ (Fin.castAddEmb _))).getD false :=
    funext (NativeRoutedLookup.onBanks_record route x (fun _ _ => hFresh _) i)
  have h := NativeRoutedLookup.run_basis (NativeRoutedLookup.onBanks route) f x hClean
  simpa only [NativeRoutedLookup.toggle, hResult, Bool.false_xor, hRecord] using h

/-- Fixed wires for the input message and its initial stack configuration. -/
abbrev inputCodecWidth (cap : ℕ) : ℕ :=
  2 * cap + NativeProgramInterpreter.width (cvqcPrivate7_count A cap) (cvqcPrivate7_count A cap) 2

abbrev inputCodecLayout (cap : ℕ) : NativeRoutedLookup.Layout (inputCodecWidth A cap) (2 * cap) (cvqcPrivate7_count A cap) 2 :=
  NativeRoutedLookup.onBanks (inputRoute A cap)

def inputCodec (cap : ℕ) : Layered (inputCodecWidth A cap) :=
  NativeRoutedLookup.circuit (inputCodecLayout A cap) (inputTable A cap)

/-- Exact Clifford+T initialization from the padded verifier-message bank. -/
theorem inputCodec_basis (cap : ℕ) (w : Str) (x : Qubits (inputCodecWidth A cap))
    (hInput : x ∘ (inputCodecLayout A cap).gather.input = paddedBank cap w)
    (hFresh : ∀ j, x ((inputCodecLayout A cap).lookup j) = false) :
    runLayered (inputCodec A cap) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (inputCodecLayout A cap)) x
        (pack (inputRegisters A cap w))) := by
  have h := cvqcPrivate7_run_fresh_lookup (inputRoute A cap) (inputTable A cap) x hFresh
  change runLayered (inputCodec A cap) (basisAmplitudes x) =
    basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (inputCodecLayout A cap)) x
      (fun o => inputTable A cap o (fun j => ((inputRoute A cap o j).map
        (x ∘ (inputCodecLayout A cap).gather.input)).getD false))) at h
  simpa only [hInput, inputTable_correct] using h

/-- Fixed registers for the halting stack configuration and its padded output. -/
abbrev outputCodecWidth (cap : ℕ) : ℕ :=
  cvqcPrivate7_count A cap + NativeProgramInterpreter.width (2 * cap) (2 * cap) 2

abbrev outputCodecLayout (cap : ℕ) : NativeRoutedLookup.Layout (outputCodecWidth A cap) (cvqcPrivate7_count A cap) (2 * cap) 2 :=
  NativeRoutedLookup.onBanks (outputRoute A cap)

def outputCodec (cap : ℕ) : Layered (outputCodecWidth A cap) :=
  NativeRoutedLookup.circuit (outputCodecLayout A cap) (outputTable cap)

/-- Exact Clifford+T readout into a fixed-size presence/value register. -/
theorem outputCodec_basis (cap : ℕ) (w : Str) (x : Qubits (outputCodecWidth A cap))
    (hInput : x ∘ (outputCodecLayout A cap).gather.input = pack (outputRegisters A cap w))
    (hFresh : ∀ j, x ((outputCodecLayout A cap).lookup j) = false) :
    runLayered (outputCodec A cap) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (outputCodecLayout A cap)) x
        (paddedBank cap w)) := by
  have h := cvqcPrivate7_run_fresh_lookup (outputRoute A cap) (outputTable cap) x hFresh
  change runLayered (outputCodec A cap) (basisAmplitudes x) =
    basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (outputCodecLayout A cap)) x
      (fun o => outputTable cap o (fun j => ((outputRoute A cap o j).map
        (x ∘ (outputCodecLayout A cap).gather.input)).getD false))) at h
  simpa only [hInput, outputTable_correct] using h

theorem inputCodec_valid (cap : ℕ) : ∀ l ∈ inputCodec A cap, LayerOk l :=
  NativeRoutedLookup.circuit_valid _ _

theorem outputCodec_valid (cap : ℕ) : ∀ l ∈ outputCodec A cap, LayerOk l :=
  NativeRoutedLookup.circuit_valid _ _

theorem inputCodec_numInstr_le (cap : ℕ) : numInstr (inputCodec A cap) ≤ 131920 * cvqcPrivate7_count A cap := by
  have h := NativeRoutedLookup.circuit_numInstr_le (inputCodecLayout A cap) (inputTable A cap)
  calc
    numInstr (inputCodec A cap) ≤ _ := h
    _ = 131920 * cvqcPrivate7_count A cap := by ring

theorem outputCodec_numInstr_le (cap : ℕ) : numInstr (outputCodec A cap) ≤ 131920 * (2 * cap) := by
  have h := NativeRoutedLookup.circuit_numInstr_le (outputCodecLayout A cap) (outputTable cap)
  calc
    numInstr (outputCodec A cap) ≤ _ := h
    _ = 131920 * (2 * cap) := by ring

end Codec

end

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackPaddedCircuit


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms QAlgorithms.Complexity Turing E261Clock

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private def cvqcPrivate8_firstBank (a b c : ℕ) : Fin a ↪ Fin (a + b + c) :=
  Fin.castLEEmb (by omega)

private def cvqcPrivate8_middleBank (a b c : ℕ) : Fin b ↪ Fin (a + b + c) :=
  (Fin.natAddEmb a).trans (Fin.castAddEmb c)

private def cvqcPrivate8_lastBank (a b c : ℕ) : Fin c ↪ Fin (a + b + c) :=
  Fin.natAddEmb (a + b)

private theorem cvqcPrivate8_first_ne_middle {a b c : ℕ} (i : Fin a) (j : Fin b) :
    cvqcPrivate8_firstBank a b c i ≠ cvqcPrivate8_middleBank a b c j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = a + j.val at h
  have hi := i.isLt
  omega

private theorem cvqcPrivate8_first_ne_last {a b c : ℕ} (i : Fin a) (j : Fin c) :
    cvqcPrivate8_firstBank a b c i ≠ cvqcPrivate8_lastBank a b c j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = a + b + j.val at h
  have hi := i.isLt
  omega

private theorem cvqcPrivate8_middle_ne_last {a b c : ℕ} (i : Fin b) (j : Fin c) :
    cvqcPrivate8_middleBank a b c i ≠ cvqcPrivate8_lastBank a b c j := by
  intro he
  have h := congrArg Fin.val he
  change a + i.val = a + b + j.val at h
  have hi := i.isLt
  omega

private def cvqcPrivate8_copy {n k : ℕ} (i o : Fin k ↪ Fin n) (h : ∀ a b, i a ≠ o b) :
    NativeWireGather.Layout n k k := ⟨i, o, h, some⟩

private theorem cvqcPrivate8_copy_on_zero {n k : ℕ} (L : NativeWireGather.Layout n k k)
    (hRoute : ∀ i, L.route i = some i) (x : Qubits n) (hz : ∀ j, x (L.output j) = false) :
    NativeWireGather.gatherBasis L x = Steane.replaceBits L.output x (x ∘ L.input) := by
  funext j
  by_cases hj : ∃ a, L.output a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [NativeWireGather.gatherBasis_output, hz, Bool.false_xor, Steane.replaceBits_inside]
    simp [NativeWireGather.gathered, hRoute]
  · rw [NativeWireGather.gatherBasis_outside _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]

private theorem cvqcPrivate8_replace_off {n m k : ℕ} (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m)
    (h : ∀ i j, e i ≠ f j) (x : Qubits m) (y : Qubits n) :
    Steane.replaceBits e x y ∘ f = x ∘ f := by
  funext j
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, he⟩ => h i j he)

private theorem cvqcPrivate8_replace_composed {k n m : ℕ} (e : Fin k ↪ Fin n) (f : Fin n ↪ Fin m)
    (x : Qubits m) (y : Qubits k) :
    Steane.replaceBits (e.trans f) x y ∘ f = Steane.replaceBits e (x ∘ f) y := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact (Steane.replaceBits_inside (e.trans f) x y i).trans (Steane.replaceBits_inside e _ y i).symm
  · have hf : ¬∃ i, (e.trans f) i = f j := fun ⟨i, hi⟩ => hj ⟨i, f.injective hi⟩
    change Steane.replaceBits (e.trans f) x y (f j) = _
    rw [Steane.replaceBits_outside _ _ _ _ hf, Steane.replaceBits_outside _ _ _ _ hj]
    rfl

section Pipeline

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

/-- Disjoint frontend, simulation and readout blocks. -/
abbrev width (cap t : ℕ) :=
  inputCodecWidth A cap + historyWidth A.tm.m cap t + outputCodecWidth A cap

abbrev frontend (cap t : ℕ) :=
  cvqcPrivate8_firstBank (inputCodecWidth A cap) (historyWidth A.tm.m cap t) (outputCodecWidth A cap)

abbrev worker (cap t : ℕ) :=
  cvqcPrivate8_middleBank (inputCodecWidth A cap) (historyWidth A.tm.m cap t) (outputCodecWidth A cap)

abbrev backend (cap t : ℕ) :=
  cvqcPrivate8_lastBank (inputCodecWidth A cap) (historyWidth A.tm.m cap t) (outputCodecWidth A cap)

/-- Padded input bank of the assembled circuit. -/
def inputWire (cap t : ℕ) : Fin (2 * cap) ↪ Fin (width A cap t) :=
  (inputCodecLayout A cap).gather.input.trans (frontend A cap t)

/-- Padded output bank of the assembled circuit. -/
def outputWire (cap t : ℕ) : Fin (2 * cap) ↪ Fin (width A cap t) :=
  (NativeRoutedLookup.dataWire (outputCodecLayout A cap)).trans (backend A cap t)

def startCopy (cap t : ℕ) :
    NativeWireGather.Layout (width A cap t) (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)
      (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap) :=
  cvqcPrivate8_copy ((NativeRoutedLookup.dataWire (inputCodecLayout A cap)).trans (frontend A cap t))
    ((historySource A.tm.m cap t 0).trans (worker A cap t))
    (fun _ _ => cvqcPrivate8_first_ne_middle _ _)

def finishCopy (cap t : ℕ) :
    NativeWireGather.Layout (width A cap t) (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)
      (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap) :=
  cvqcPrivate8_copy ((historySource A.tm.m cap t (Fin.last t)).trans (worker A cap t))
    ((outputCodecLayout A cap).gather.input.trans (backend A cap t))
    (fun _ _ => cvqcPrivate8_middle_ne_last _ _)

/-- Native padded input conversion, stack execution and padded output conversion. -/
def circuit (cap t : ℕ) : Layered (width A cap t) :=
  Steane.embedCircuit (frontend A cap t) (inputCodec A cap) ++
    NativeWireGather.circuit (startCopy A cap t) ++
    Steane.embedCircuit (worker A cap t) (historyCircuit A.tm.m cap t) ++
    NativeWireGather.circuit (finishCopy A cap t) ++
    Steane.embedCircuit (backend A cap t) (outputCodec A cap)

/-- Initialize the entire circuit from the padded classical input. -/
def initialBasis (cap t : ℕ) (w : Str) : Qubits (width A cap t) :=
  Steane.replaceBits (inputWire A cap t) (fun _ => false) (paddedBank cap w)

private theorem cvqcPrivate8_run_append {n : ℕ} (c d : Layered n) (ψ : QState n) :
    runLayered (c ++ d) ψ = runLayered d (runLayered c ψ) :=
  List.foldl_append ..

private theorem cvqcPrivate8_read_front_zero (cap t : ℕ) (w : Str) (j : Fin
    (NativeProgramInterpreter.width (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)
      (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap) 2)) :
    initialBasis A cap t (w) (frontend A cap t ((inputCodecLayout A cap).lookup j)) = false := by
  apply Steane.replaceBits_outside
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val ((frontend A cap t).injective hi)
  change i.val = 2 * cap + j.val at he
  have hi' := i.isLt
  omega

theorem circuit_valid (cap t : ℕ) : ∀ l ∈ circuit A cap t, LayerOk l := by
  intro l hl
  simp only [circuit, List.mem_append] at hl
  rcases hl with (((hl | hl) | hl) | hl) | hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (inputCodec_valid A cap) _ hl
  · exact NativeWireGather.circuit_valid _ _ hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (historyCircuit_valid A.tm.m cap t) _ hl
  · exact NativeWireGather.circuit_valid _ _ hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (outputCodec_valid A cap) _ hl

private theorem cvqcPrivate8_numInstr_append {n : ℕ} (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by
  simp [numInstr]

/-- The frontend and readout use a constant number of gates per bit, plus one
CNOT per configuration field at each transfer. -/
theorem circuit_numInstr_le (cap t : ℕ) :
    numInstr (circuit A cap t) ≤ t * (numInstr (nativeStep A.tm.m cap) +
      fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap) + 131922 * fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap + 131920 * (2 * cap) := by
  simp only [circuit, cvqcPrivate8_numInstr_append, NativeRoutedLookup.embedCircuit_numInstr]
  have hIn := inputCodec_numInstr_le A cap
  have hStart := NativeWireGather.circuit_numInstr_le (startCopy A cap t)
  have hWork := historyCircuit_numInstr_le A.tm.m cap t
  have hFinish := NativeWireGather.circuit_numInstr_le (finishCopy A cap t)
  have hOut := outputCodec_numInstr_le A cap
  change numInstr (inputCodec A cap) ≤ 131920 * fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap at hIn
  omega

end Pipeline

section Correctness

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The actual fixed native circuit reads the padded message and yields the exact
padded result, with no host-side decisions during circuit execution. -/
theorem circuit_padded_correct (w : Str) (t cap : ℕ) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (circuit M.toTM2ComputableAux cap t)
      (basisAmplitudes (initialBasis M.toTM2ComputableAux cap t w)) = basisAmplitudes y ∧
      y ∘ outputWire M.toTM2ComputableAux cap t = paddedBank cap (f w) := by
  let A := M.toTM2ComputableAux
  let original := initialBasis A cap t w
  let inBox := frontend A cap t
  let runBox := worker A cap t
  let outBox := backend A cap t
  let start := startCopy A cap t
  let finish := finishCopy A cap t
  let initial := inputRegisters A cap w
  let terminal := outputRegisters A cap (f w)
  let inLocal := original ∘ inBox
  let inNew := Steane.replaceBits (NativeRoutedLookup.dataWire (inputCodecLayout A cap)) inLocal (pack initial)
  let a := Steane.replaceBits inBox original inNew
  have hInput : inLocal ∘ (inputCodecLayout A cap).gather.input = paddedBank cap w :=
    funext (Steane.replaceBits_inside (inputWire A cap t) (fun _ => false) (paddedBank cap w))
  have hA : runLayered (Steane.embedCircuit inBox (inputCodec A cap)) (basisAmplitudes original) =
      basisAmplitudes a :=
    Steane.runEmbedded_basis _ _ _ _ (inputCodec_basis A cap w inLocal hInput (cvqcPrivate8_read_front_zero A cap t w))
  have hARun : a ∘ runBox = fun _ => false := by
    rw [show a ∘ runBox = original ∘ runBox from cvqcPrivate8_replace_off inBox runBox cvqcPrivate8_first_ne_middle _ _]
    funext j
    exact Steane.replaceBits_outside (inputWire A cap t) (fun _ => false) (paddedBank cap w) (runBox j)
      (fun ⟨i, hi⟩ => cvqcPrivate8_first_ne_middle ((inputCodecLayout A cap).gather.input i) j hi)
  have hAOut : a ∘ outBox = fun _ => false := by
    rw [show a ∘ outBox = original ∘ outBox from cvqcPrivate8_replace_off inBox outBox cvqcPrivate8_first_ne_last _ _]
    funext j
    exact Steane.replaceBits_outside (inputWire A cap t) (fun _ => false) (paddedBank cap w) (outBox j)
      (fun ⟨i, hi⟩ => cvqcPrivate8_first_ne_last ((inputCodecLayout A cap).gather.input i) j hi)
  have hStart : a ∘ start.input = pack initial := by
    funext j
    change a (inBox (NativeRoutedLookup.dataWire (inputCodecLayout A cap) j)) = _
    exact (Steane.replaceBits_inside _ _ _ _).trans (Steane.replaceBits_inside _ _ _ _)
  let b := Steane.replaceBits start.output a (pack initial)
  have hB : runLayered (NativeWireGather.circuit start) (basisAmplitudes a) = basisAmplitudes b := by
    have hZero (i : Fin (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)) : a (start.output i) = false :=
      congrFun hARun (historySource A.tm.m cap t 0 i)
    rw [NativeWireGather.run_basis, cvqcPrivate8_copy_on_zero start (fun _ => rfl) _ hZero, hStart]
  have hBRun : b ∘ runBox = historyInput A.tm.m cap t initial := by
    change Steane.replaceBits ((historySource A.tm.m cap t 0).trans runBox) a (pack initial) ∘ runBox = _
    rw [cvqcPrivate8_replace_composed, hARun]
    rfl
  obtain ⟨endRun, hCRun, hEndRun⟩ := historyCircuit_witness M w t cap hTime hCap
  change runLayered (historyCircuit A.tm.m cap t) (basisAmplitudes (historyInput A.tm.m cap t initial)) =
    basisAmplitudes endRun at hCRun
  let c := Steane.replaceBits runBox b endRun
  have hC : runLayered (Steane.embedCircuit runBox (historyCircuit A.tm.m cap t)) (basisAmplitudes b) =
      basisAmplitudes c := Steane.runEmbedded_basis _ _ _ _ (by rwa [hBRun])
  have hCOut : c ∘ outBox = fun _ => false := by
    rw [show c ∘ outBox = b ∘ outBox from cvqcPrivate8_replace_off runBox outBox cvqcPrivate8_middle_ne_last _ _]
    rw [show b ∘ outBox = a ∘ outBox from cvqcPrivate8_replace_off start.output outBox (fun _ _ => cvqcPrivate8_middle_ne_last _ _) _ _]
    exact hAOut
  have hFinish : c ∘ finish.input = pack terminal := by
    funext i
    change Steane.replaceBits runBox b endRun (runBox (historySource A.tm.m cap t (Fin.last t) i)) = _
    rw [Steane.replaceBits_inside]
    exact hEndRun i
  let d := Steane.replaceBits finish.output c (pack terminal)
  have hD : runLayered (NativeWireGather.circuit finish) (basisAmplitudes c) = basisAmplitudes d := by
    have hZero (i : Fin (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)) : c (finish.output i) = false :=
      congrFun hCOut ((outputCodecLayout A cap).gather.input i)
    rw [NativeWireGather.run_basis, cvqcPrivate8_copy_on_zero finish (fun _ => rfl) _ hZero, hFinish]
  let outLocal := d ∘ outBox
  have hOutShape : outLocal = Steane.replaceBits (outputCodecLayout A cap).gather.input
      (fun _ => false) (pack terminal) := by
    change Steane.replaceBits ((outputCodecLayout A cap).gather.input.trans outBox) c (pack terminal) ∘ outBox = _
    rw [cvqcPrivate8_replace_composed, hCOut]
  have hOutInput : outLocal ∘ (outputCodecLayout A cap).gather.input = pack terminal := by
    rw [hOutShape]
    exact funext (Steane.replaceBits_inside _ _ _)
  have hOutFresh (j : Fin (NativeProgramInterpreter.width (2 * cap) (2 * cap) 2)) :
      outLocal ((outputCodecLayout A cap).lookup j) = false := by
    rw [hOutShape]
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val = fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap + j.val at he
    have hi' : i.val < fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap := i.isLt
    omega
  let outNew := Steane.replaceBits (NativeRoutedLookup.dataWire (outputCodecLayout A cap)) outLocal
    (paddedBank cap (f w))
  let y := Steane.replaceBits outBox d outNew
  have hY : runLayered (Steane.embedCircuit outBox (outputCodec A cap)) (basisAmplitudes d) =
      basisAmplitudes y :=
    Steane.runEmbedded_basis _ _ _ _ (outputCodec_basis A cap (f w) outLocal hOutInput hOutFresh)
  refine ⟨y, ?_, ?_⟩
  · change runLayered (circuit A cap t) (basisAmplitudes original) = _
    rw [circuit, cvqcPrivate8_run_append, cvqcPrivate8_run_append, cvqcPrivate8_run_append, cvqcPrivate8_run_append, hA, hB, hC, hD, hY]
  · funext i
    exact (Steane.replaceBits_inside _ _ _ _).trans (Steane.replaceBits_inside _ _ _ _)

/-- The ordered report can be decoded to the original variable-length result. -/
theorem circuit_correct (w : Str) (t cap : ℕ) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (circuit M.toTM2ComputableAux cap t)
      (basisAmplitudes (initialBasis M.toTM2ComputableAux cap t w)) = basisAmplitudes y ∧
      unpadBank (y ∘ outputWire M.toTM2ComputableAux cap t) = f w := by
  obtain ⟨y, hRun, hRead⟩ := circuit_padded_correct M w t cap hTime hCap
  refine ⟨y, hRun, ?_⟩
  rw [hRead, unpadBank_paddedBank, List.take_of_length_le (witness_output_fits M w t cap hTime hCap)]

end Correctness

end

end QSampVerif.BoundedStackExecution.Padded

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackPaddedRound


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms QAlgorithms.Complexity Turing E261Clock
open scoped Classical

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

theorem xmask_ofFn {n m : ℕ} (e : Fin n ↪ Fin m) (s : Str) :
    xmask (List.ofFn e) s = Steane.replaceBits e (fun _ => false) (fun i => s.getD i.val false) := by
  let hLen : (List.ofFn e).length = n := List.length_ofFn
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [xmask, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.get_ofFn]
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    constructor
    · rintro ⟨i, hi, hb⟩
      have he : Fin.cast hLen i = a := e.injective hi
      exact (congrArg (fun t : Fin n => s.getD t.val false) he).symm.trans hb
    · intro hb
      exact ⟨Fin.cast hLen.symm a, by simp only [Fin.cast_cast, Fin.cast_eq_self], hb⟩
  · rw [Steane.replaceBits_outside _ _ _ _ hj]
    constructor
    · rintro ⟨i, hi, _⟩
      exact (hj ⟨Fin.cast hLen i, hi⟩).elim
    · simp

private theorem cvqcPrivate9_load_basis {n : ℕ} (wires : List (Fin n)) (w : Str) :
    loadX wires w (zeroState n) = basisAmplitudes (xmask wires w) := by
  funext y
  have h : (fun i => xor (y i) (xmask wires w i)) = (fun _ => false) ↔ y = xmask wires w := by
    constructor
    · intro he
      funext i
      have hi := congrFun he i
      cases hY : y i <;> cases hM : xmask wires w i <;> simp_all
    · intro he
      subst y
      funext i
      cases xmask wires w i <;> rfl
  simp only [loadX, zeroState, basisAmplitudes, h]

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

/-- Run the padded classical computation through the published round interface. -/
def roundStep (cap t : ℕ) : RoundStep (width A cap t) where
  inW := List.ofFn (inputWire A cap t)
  circ := circuit A cap t
  outW := List.ofFn (outputWire A cap t)

theorem roundStep_valid (cap t : ℕ) :
    (roundStep A cap t).inW.Nodup ∧ (roundStep A cap t).outW.Nodup ∧
      ∀ l ∈ (roundStep A cap t).circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective (inputWire A cap t).injective,
    List.nodup_ofFn_ofInjective (outputWire A cap t).injective, circuit_valid A cap t⟩

private theorem cvqcPrivate9_roundStep_load (cap t : ℕ) (w : Str) :
    loadX (roundStep A cap t).inW (padEnc w) (zeroState (width A cap t)) =
      basisAmplitudes (initialBasis A cap t w) := by
  rw [cvqcPrivate9_load_basis]
  change basisAmplitudes (xmask (List.ofFn (inputWire A cap t)) (padEnc w)) = _
  rw [xmask_ofFn]
  rfl

section Correctness

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The published input operation followed by the fixed circuit deterministically
produces the ordered, padded classical result. -/
theorem roundStep_correct (w : Str) (cap t : ℕ) (ht : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    let step := roundStep M.toTM2ComputableAux cap t
    ∃ y, runLayered step.circ (loadX step.inW (padEnc w) (zeroState (width M.toTM2ComputableAux cap t))) =
      basisAmplitudes y ∧
      (step.outW.map y) = List.ofFn (paddedBank cap (f w)) := by
  dsimp only
  rw [cvqcPrivate9_roundStep_load]
  obtain ⟨y, hy, hPadded⟩ := circuit_padded_correct M w t cap ht hCap
  refine ⟨y, hy, ?_⟩
  change (List.ofFn (outputWire M.toTM2ComputableAux cap t)).map y = _
  rw [List.map_ofFn, hPadded]

end Correctness

private theorem cvqcPrivate9_eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

/-- Every classical polynomial-time function has fixed valid Clifford+T rounds
for its bounded input lengths. Their widths and gate counts have one polynomial
bound, and the ordered reports are the original padded output strings. -/
theorem exists_poly_size_rounds {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ capacity size : Polynomial ℕ, ∀ N : ℕ,
      ∃ n : ℕ, ∃ step : RoundStep n,
        step.inW.Nodup ∧ step.outW.Nodup ∧ (∀ l ∈ step.circ, LayerOk l) ∧
        n + numInstr step.circ ≤ size.eval N ∧
        ∀ w : Str, w.length ≤ N → ∃ y,
          runLayered step.circ (loadX step.inW (padEnc w) (zeroState n)) = basisAmplitudes y ∧
          step.outW.map y = List.ofFn (paddedBank (capacity.eval N) (f w)) := by
  obtain ⟨M⟩ := hf
  let B := FiniteStackAlphabet.normalize M
  let _ (k : B.tm.K) : Fintype (B.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet M k
  let μ := pushMax B.tm.m
  let capacity := Polynomial.X + B.time * Polynomial.C μ
  let fields := Polynomial.C (Fintype.card B.tm.Λ) + Polynomial.C (Fintype.card B.tm.σ) +
    capacity * Polynomial.C (∑ k, Fintype.card (B.tm.Γ k))
  let arity := lookupArity B.tm.m
  let scale := 2 * arity + 2 ^ arity * (2 * (2 + 35 * (126 * (arity + 1) + 92)) + 75)
  let widthRow (inputs outputs : Polynomial ℕ) (bits : ℕ) :=
    inputs + outputs + outputs * Polynomial.C bits + Polynomial.C bits + 5
  let widthBound := widthRow (2 * capacity) fields 2 +
    (B.time + 1) * widthRow fields fields arity + widthRow fields (2 * capacity) 2
  let gateBound := B.time * (fields * Polynomial.C (scale + 1)) + 131922 * fields + 131920 * (2 * capacity)
  refine ⟨capacity, widthBound + gateBound, fun N => ?_⟩
  let cap := capacity.eval N
  let t := B.time.eval N
  let A := B.toTM2ComputableAux
  let n := width A cap t
  let step := roundStep A cap t
  have hFields : fields.eval N = fieldCount B.tm.Γ B.tm.Λ B.tm.σ cap := by
    simp only [fields, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, fieldCount_eq, cap]
  have hWidth : n = widthBound.eval N := by
    simp only [widthBound, widthRow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_ofNat, Polynomial.eval_one, hFields]
    change width A cap t = _
    unfold width
    simp only [inputCodecWidth, outputCodecWidth, historyWidth, nativeStepWidth, NativeProgramInterpreter.width]
    change _ = (2 * cap + _ + _ * 2 + 2 + 5) + (t + 1) * (_ + _ + _ * arity + arity + 5) +
      (_ + 2 * cap + 2 * cap * 2 + 2 + 5)
    simp only [Nat.add_assoc]
    rfl
  have hStep : numInstr (nativeStep B.tm.m cap) ≤ fieldCount B.tm.Γ B.tm.Λ B.tm.σ cap * scale := by
    simpa only [fieldCount_eq, scale, arity] using nativeStep_numInstr_le B.tm.m cap
  have hGates : numInstr step.circ ≤ gateBound.eval N := by
    have hHist := Nat.mul_le_mul_left t (Nat.add_le_add_right hStep (fieldCount B.tm.Γ B.tm.Λ B.tm.σ cap))
    have hG := (circuit_numInstr_le A cap t).trans
      (Nat.add_le_add_right (Nat.add_le_add_right hHist _) _)
    refine hG.trans_eq ?_
    simp only [gateBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_C, hFields]
    change _ = t * (_ * (scale + 1)) + _ + 131920 * (2 * cap)
    ring
  obtain ⟨hIn, hOut, hOk⟩ := roundStep_valid A cap t
  refine ⟨n, step, hIn, hOut, hOk, ?_, ?_⟩
  · simpa only [Polynomial.eval_add, hWidth] using Nat.add_le_add_left hGates n
  · intro w hw
    have ht : B.time.eval w.length ≤ t := cvqcPrivate9_eval_monotone B.time hw
    have hCap : w.length + t * pushMax B.tm.m ≤ cap := by
      simpa only [cap, capacity, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        using Nat.add_le_add_right hw (t * μ)
    exact roundStep_correct B w cap t ht hCap

end

end QSampVerif.BoundedStackExecution.Padded

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeBoundedStackBudget


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms QAlgorithms.Complexity Turing
open E261Clock
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- For one fixed classical machine the physical work width and gate
count are bounded by polynomials in a common time and capacity bound. -/
theorem boundedCircuit_polynomials {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (M.tm.Γ k)] :
    ∃ work gates : Polynomial ℕ, ∀ (N cap t : ℕ), cap ≤ N → t ≤ N →
      width M.toTM2ComputableAux cap t ≤ work.eval N ∧ numInstr (circuit M.toTM2ComputableAux cap t) ≤ gates.eval N := by
  let A := M.toTM2ComputableAux
  let fields : Polynomial ℕ := Polynomial.C (Fintype.card M.tm.Λ)+Polynomial.C (Fintype.card M.tm.σ)+
    Polynomial.X * Polynomial.C (∑ k, Fintype.card (M.tm.Γ k))
  let arity := lookupArity M.tm.m
  let scale := 2*arity+2^arity*(2*(2+35*(126*(arity+1)+92))+75)
  let row (ins outs : Polynomial ℕ) (bits : ℕ) := ins+outs+outs*Polynomial.C bits+Polynomial.C bits+5
  let work := row (2*Polynomial.X) fields 2+(Polynomial.X+1)*row fields fields arity+row fields (2*Polynomial.X) 2
  let gates := Polynomial.X*(fields*Polynomial.C (scale+1))+131922*fields+131920*(2*Polynomial.X)
  refine ⟨work,gates,?_⟩
  intro N cap t hCap hTime
  let F := fieldCount M.tm.Γ M.tm.Λ M.tm.σ cap
  let FN := fields.eval N
  have hFields : F ≤ FN := by
    simpa only [F,FN,fields,fieldCount_eq,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X] using
      Nat.add_le_add_left (Nat.mul_le_mul_right (∑ k, Fintype.card (M.tm.Γ k)) hCap)
        (Fintype.card M.tm.Λ+Fintype.card M.tm.σ)
  constructor
  · have hW : width A cap t =
        (2*cap+F+F*2+2+5)+(t+1)*(F+F+F*arity+arity+5)+(F+2*cap+2*cap*2+2+5) := by
      unfold width
      simp only [inputCodecWidth,outputCodecWidth,historyWidth,nativeStepWidth,NativeProgramInterpreter.width]
      simp only [Nat.add_assoc]
      rfl
    rw [show width M.toTM2ComputableAux cap t = width A cap t from rfl,hW]
    simp only [work,row,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
    change _ ≤ (2*N+FN+FN*2+2+5)+(N+1)*(FN+FN+FN*arity+arity+5)+(FN+2*N+2*N*2+2+5)
    gcongr
  · have hStep : numInstr (nativeStep M.tm.m cap) ≤ F*scale := by
      simpa only [F,fieldCount_eq,scale,arity] using nativeStep_numInstr_le M.tm.m cap
    have hHist := Nat.mul_le_mul_left t (Nat.add_le_add_right hStep F)
    have hG := (circuit_numInstr_le A cap t).trans (Nat.add_le_add_right (Nat.add_le_add_right hHist _) _)
    refine hG.trans ?_
    change t*(F*scale+F)+131922*F+131920*(2*cap) ≤ _
    simp only [gates,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    change _ ≤ N*(FN*(scale+1))+131922*FN+131920*(2*N)
    rw [show F*scale+F = F*(scale+1) by ring]
    gcongr

end QSampVerif.BoundedStackExecution.Padded

end


