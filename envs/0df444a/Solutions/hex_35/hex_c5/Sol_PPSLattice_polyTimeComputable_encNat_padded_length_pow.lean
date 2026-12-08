-- Prove2me | solution 1 for PPSLattice.polyTimeComputable_encNat_padded_length_pow
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:36:23.492552+00:00
-- url     : https://prove2.me/submissions/feb00cd6-58c8-436c-9c39-674076321be1

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability

open QAlgorithms.Complexity OAI.MetricKMedian.Binary Turing
set_option autoImplicit false

namespace PPSLattice

private abbrev unaryTransducer : Transducer where
  Q := Fin 3
  initial := 0
  next q _ := if q = 0 then (1, [true]) else if q = 1 then (2, []) else (0, [])
  finish _ := [false]

private theorem run_unaryTransducer (w : Str) :
    unaryTransducer.run 0 (encodeList encodeBool w) = encNat w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: unaryTransducer.run 0 (encodeList encodeBool w) = encNat (w.length + 1)
    rw [ih]
    rfl

/-- Render the length of an input list as unary, using the standard Boolean list encoding. -/
noncomputable def unaryListLength : PolyProgram (encodeList encodeBool) id
    (fun w : Str => encNat w.length) :=
  unaryTransducer.program.of_word run_unaryTransducer

private abbrev tallyTransducer : Transducer where
  Q := Bool
  initial := true
  next active b := let keep := active && b; (keep, if keep then [true] else [])
  finish _ := []

private theorem run_tally_false (w : Str) : tallyTransducer.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_tally_true (w : Str) : tallyTransducer.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => exact run_tally_false w
    | true => exact congrArg (true :: ·) ih

/-- Recover the tally bits from a unary encoding, ignoring any suffix after its first zero. -/
noncomputable def unaryTally : PolyProgram id id (fun w : Str => w.takeWhile id) :=
  tallyTransducer.program.congr _ run_tally_true

private theorem repeatedLength (x y : Str) :
    (x.flatMap fun _ => y).length = x.length * y.length := by
  induction x with
  | nil => simp
  | cons a x ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Multiply two tally counts and emit the product in unary with one terminating zero. -/
noncomputable def unaryTallyMultiply : PolyProgram (encodePair id id) id
    (fun x : Str × Str => encNat (x.1.length * x.2.length)) := by
  let e := encodeList encodeBool
  let prepare := PolyProgram.wordAsList.product PolyProgram.wordAsList
  let step := PolyProgram.fst e encodeBool
  let repeatWord := step.listFlatMapWith false false
  exact ((prepare.comp repeatWord).comp unaryListLength).congr _ (fun x => by
    change encNat ((x.2.flatMap fun _ => x.1).length) = _
    rw [repeatedLength, Nat.mul_comm])


end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary
set_option autoImplicit false

namespace PPSLattice

private noncomputable def padTwo : PolyProgram id id (fun w : Str => w ++ [true, true]) :=
  ((PolyProgram.identity id).fanout (PolyProgram.constant id id [true, true])).comp PolyProgram.append

/-- Given a fixed exponent, compute the corresponding unary power of the padded input length. -/
noncomputable def tallyPower : (c : ℕ) → PolyProgram id id
    (fun w : Str => List.replicate ((w.length + 2) ^ c) true)
  | 0 => PolyProgram.constant id id [true]
  | c + 1 =>
    ((((tallyPower c).fanout padTwo).comp unaryTallyMultiply).comp unaryTally).congr _ (fun w => by
      simp [Function.comp_def, encNat, pow_succ])

/-- For any fixed exponent, a machine can write a tally of that power of the padded input length. -/
theorem _root_.solution (c : ℕ) :
    PolyTimeComputable (fun w : Str => encNat ((w.length + 2) ^ c)) := by
  let P := (((tallyPower c).fanout (PolyProgram.constant id id [false])).comp
    PolyProgram.append).congr _ (fun _ => rfl)
  exact ⟨P.stock⟩


end PPSLattice

#print axioms solution
