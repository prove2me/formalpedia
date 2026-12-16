-- Prove2me | Definitions.hex_f4.hex_80.Def_CVQC_QuantumCircuits_406c54402f
-- name    : CVQC_QuantumCircuits_406c54402f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T17:33:18.609803+00:00
-- url     : https://prove2.me/theorems/f4800619-9a18-5884-a067-d9056f737ede
-- title:
--   Dyadic endpoint arithmetic and native packet circuitry
-- statement:
--   - **Dyadic Endpoint Bits.** Add fixed boundary bits around the root digits or around a zero word of the same length.
--   - **Comparator Emitter.** A one-bit tag followed by one or three self-delimiting unary wire indices.
--   - **Real Ticket Matrix.** An exact clean-workspace amplitude law gives the block-diagonal matrix of the selector on the initialized workspace slice.
--   - **Physical Emitter.** One tag bit, then one or three self-delimiting unary wire indices.
--
--   The corresponding formal source files are [Lem_QSampVerif_DyadicEndpointBits](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DyadicEndpointBits.lean), [Lem_QSampVerif_ComparatorEmitter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ComparatorEmitter.lean), [Lem_QSampVerif_RealTicketMatrix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealTicketMatrix.lean), [Lem_QSampVerif_PhysicalEmitter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PhysicalEmitter.lean), [Lem_QSampVerif_GateWordReverse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GateWordReverse.lean), [Lem_QSampVerif_ThresholdInterleave](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ThresholdInterleave.lean), [Lem_QSampVerif_TicketWordAssembly](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketWordAssembly.lean), [Lem_QSampVerif_NativePacketLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketLayout.lean), [Lem_QSampVerif_UnaryClippedDifference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UnaryClippedDifference.lean), [Lem_QSampVerif_NativePacketCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketCircuit.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DyadicEndpointBits.lean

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

import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_26.hex_75.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime
import Definitions.hex_6d.hex_ac.Def_QSampVerif_E261ClockStackGrowth
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DyadicEndpointBits


set_option autoImplicit false

namespace QSampVerif.DyadicTickets

open QSampVerif.BinaryTM2

private theorem cvqcPrivate1_ticketTotal (p : ℕ) : (2 : ℕ) ^ (p + 3) = 8 * 2 ^ p := by
  rw [pow_add (2 : ℕ) p 3]
  omega

theorem powerInverseSqrtTwoFloor_lt (p : ℕ) : powerInverseSqrtTwoFloor p < 2 ^ p := by
  rw [powerInverseSqrtTwoFloor_eq]
  have ha : (0 : ℝ) < ((2 : ℕ) ^ p : ℕ) := by positivity
  exact_mod_cast (inverseSqrtTwoFloor_bounds (2 ^ p)).1.trans_lt
    (mul_lt_of_lt_one_right ha inverseSqrtTwo_lt_one)

private theorem cvqcPrivate1_activeSizes_closedForm (p : ℕ) :
    activeSizes (p + 3) =
      ![2 * (2 ^ p + powerInverseSqrtTwoFloor p), 2 * (2 ^ p - powerInverseSqrtTwoFloor p),
        2 * powerInverseSqrtTwoFloor p, 2 * powerInverseSqrtTwoFloor p] := by
  let a := (2 : ℕ) ^ (p + 3) / 8
  let k := inverseSqrtTwoFloor a
  change ![2 * (a + k), 2 * (a - k), 2 * k, 2 * k] = _
  have ha : a = (2 : ℕ) ^ p := by
    rw [show a = (2 : ℕ) ^ (p + 3) / 8 from rfl, cvqcPrivate1_ticketTotal,
      Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have hk : k = powerInverseSqrtTwoFloor p := by
    rw [show k = inverseSqrtTwoFloor a from rfl, ha, powerInverseSqrtTwoFloor_eq]
  rw [ha, hk]

private theorem cvqcPrivate1_fillerSize_closedForm (p : ℕ) :
    fillerSize (p + 3) = 2 * (2 ^ p - powerInverseSqrtTwoFloor p) := by
  have hRoot := powerInverseSqrtTwoFloor_lt p
  rw [fillerSize, cvqcPrivate1_activeSizes_closedForm, Fin.sum_univ_four, cvqcPrivate1_ticketTotal]
  simp
  omega

private theorem cvqcPrivate1_sizes_closedForm (p : ℕ) :
    let a := (2 : ℕ) ^ p
    let k := powerInverseSqrtTwoFloor p
    sizes (p + 3) = ![2 * (a + k), 2 * (a - k), 2 * k, 2 * k, 2 * (a - k), 2 * (a - k)] := by
  dsimp only
  have hA (i : Fin 4) := sizes_active (p + 3) i
  rw [cvqcPrivate1_activeSizes_closedForm] at hA
  have hF (i : Fin 2) := sizes_filler (p + 3) i
  rw [cvqcPrivate1_fillerSize_closedForm] at hF
  funext i
  fin_cases i
  · exact hA 0
  · exact hA 1
  · exact hA 2
  · exact hA 3
  · exact hF 0
  · exact hF 1

theorem upper_closedForm (p : ℕ) (i : Fin 6) :
    let a := (2 : ℕ) ^ p
    let k := powerInverseSqrtTwoFloor p
    upper (p + 3) i =
      ![2 * a + 2 * k, 4 * a, 4 * a + 2 * k, 4 * a + 4 * k, 6 * a + 2 * k, 8 * a] i := by
  have hRoot := powerInverseSqrtTwoFloor_lt p
  fin_cases i <;> simp [upper, prefixSize, cvqcPrivate1_sizes_closedForm, Fin.sum_univ_succ] <;> omega

private theorem cvqcPrivate1_thresholdNumber_append (xs ys : List Bool) :
    thresholdNumber (xs ++ ys) = thresholdNumber xs + 2 ^ xs.length * thresholdNumber ys := by
  induction xs with
  | nil => simp [thresholdNumber]
  | cons b xs ih =>
    simp only [List.cons_append, thresholdNumber, List.length_cons, pow_succ, ih]
    ring

private theorem cvqcPrivate1_thresholdNumber_zeros (p : ℕ) :
    thresholdNumber (List.replicate p false) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [List.replicate_succ, thresholdNumber, ih]

/-- Add fixed boundary bits around the root digits or around a zero word of
the same length. -/
def upperBitsFromRoot (rootDigits : List Bool) : Fin 6 → List Bool :=
  let zeros := List.replicate rootDigits.length false
  ![[false] ++ rootDigits ++ [true, false, false],
    [false, false] ++ zeros ++ [true, false],
    [false] ++ rootDigits ++ [false, true, false],
    [false, false] ++ rootDigits ++ [true, false],
    [false] ++ rootDigits ++ [true, true, false],
    [false, false, false] ++ zeros ++ [true]]

theorem upperBitsFromRoot_length (rootDigits : List Bool) (i : Fin 6) :
    (upperBitsFromRoot rootDigits i).length = rootDigits.length + 4 := by
  fin_cases i <;> simp [upperBitsFromRoot]

/-- Build each lower threshold from the preceding upper threshold. -/
def lowerBitsFromRoot (rootDigits : List Bool) : Fin 6 → List Bool :=
  Fin.cases (List.replicate (rootDigits.length + 4) false)
    (fun i => upperBitsFromRoot rootDigits i.castSucc)

theorem lowerBitsFromRoot_length (rootDigits : List Bool) (i : Fin 6) :
    (lowerBitsFromRoot rootDigits i).length = rootDigits.length + 4 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lowerBitsFromRoot]
  · simpa [lowerBitsFromRoot] using upperBitsFromRoot_length rootDigits j.castSucc

theorem upperBits_eq_fromRoot (p : ℕ) (i : Fin 6) :
    upperBits (p + 3) i = upperBitsFromRoot (thresholdBits p (powerInverseSqrtTwoFloor p)) i := by
  let ds := thresholdBits p (powerInverseSqrtTwoFloor p)
  have hLen : ds.length = p := thresholdBits_length _ _
  have hVal : thresholdNumber ds = powerInverseSqrtTwoFloor p :=
    thresholdNumber_thresholdBits _ _ (powerInverseSqrtTwoFloor_lt p)
  change upperBits (p + 3) i = upperBitsFromRoot ds i
  have hWidth : (upperBits (p + 3) i).length = (upperBitsFromRoot ds i).length := by
    rw [upperBits_length, upperBitsFromRoot_length, hLen]
  apply eq_of_length_eq_value_eq hWidth
  simp only [← thresholdNumber_eq_value]
  rw [thresholdNumber_upperBits _ (by omega) _, upper_closedForm]
  fin_cases i <;>
    simp [upperBitsFromRoot, cvqcPrivate1_thresholdNumber_append, cvqcPrivate1_thresholdNumber_zeros, thresholdNumber, hVal,
      hLen, Bool.toNat] <;> omega

theorem lowerBits_eq_fromRoot (p : ℕ) (i : Fin 6) :
    lowerBits (p + 3) i = lowerBitsFromRoot (thresholdBits p (powerInverseSqrtTwoFloor p)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · apply eq_of_length_eq_value_eq (by simp [lowerBitsFromRoot])
    simp only [← thresholdNumber_eq_value]
    rw [thresholdNumber_lowerBits _ (by omega) _]
    simp [lower, lowerBitsFromRoot, cvqcPrivate1_thresholdNumber_zeros]
  · change upperBits (p + 3) j.castSucc = _
    exact upperBits_eq_fromRoot p j.castSucc

/-- Both comparator thresholds are obtained by copying the root bits or a zero
word of the same length and adding fixed prefixes and suffixes. -/
theorem endpoints_eq_fromRoot (bits : ℕ) (hbits : 3 ≤ bits) (i : Fin 6) :
    let ds := thresholdBits (bits - 3) (powerInverseSqrtTwoFloor (bits - 3))
    lowerBits bits i = lowerBitsFromRoot ds i ∧ upperBits bits i = upperBitsFromRoot ds i := by
  exact ⟨by simpa only [Nat.sub_add_cancel hbits] using lowerBits_eq_fromRoot (bits - 3) i,
    by simpa only [Nat.sub_add_cancel hbits] using upperBits_eq_fromRoot (bits - 3) i⟩

end QSampVerif.DyadicTickets

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ComparatorEmitter


set_option autoImplicit false

namespace QSampVerif.ComparatorEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

/-- A one-bit tag followed by one or three self-delimiting unary wire indices. -/
def encodeGate : ReversibleBitGate → Str
  | .flip t => false :: encNat t
  | .toffoli a b t => true :: (encNat a ++ encNat b ++ encNat t)

/-- Concatenation of individually self-delimiting instructions, in execution order. -/
def encodeWord (word : List ReversibleBitGate) : Str := word.flatMap encodeGate

private def cvqcPrivate2_readWire : Str → Option (ℕ × Str)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (cvqcPrivate2_readWire rest).map fun (n, tail) => (n + 1, tail)

private theorem cvqcPrivate2_readWire_encNat_append (n : ℕ) (rest : Str) :
    cvqcPrivate2_readWire (encNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cvqcPrivate2_readWire (true :: (encNat n ++ rest)) = _
    simp [cvqcPrivate2_readWire, ih]

/-- Consume a single instruction and return the unread suffix. -/
def decodeGate : Str → Option (ReversibleBitGate × Str)
  | [] => none
  | false :: rest => (cvqcPrivate2_readWire rest).map fun (n, tail) => (.flip n, tail)
  | true :: rest => do
    let (a, rest) ← cvqcPrivate2_readWire rest
    let (b, rest) ← cvqcPrivate2_readWire rest
    let (t, rest) ← cvqcPrivate2_readWire rest
    return (.toffoli a b t, rest)

theorem decodeGate_encodeGate_append (g : ReversibleBitGate) (rest : Str) :
    decodeGate (encodeGate g ++ rest) = some (g, rest) := by
  cases g <;> simp [decodeGate, encodeGate, List.append_assoc, cvqcPrivate2_readWire_encNat_append]

private inductive cvqcPrivate2_Counter where
  | ticket | previous
  deriving DecidableEq

private instance cvqcPrivate2_instFintypeCounter : Fintype cvqcPrivate2_Counter where
  elems := {.ticket, .previous}
  complete c := by cases c <;> decide

private inductive cvqcPrivate2_Field where
  | tag (bit : Bool)
  | wire (counter : cvqcPrivate2_Counter) (next : Bool)

private def cvqcPrivate2_fieldNumber (x p : ℕ) : cvqcPrivate2_Counter → ℕ
  | .ticket => x
  | .previous => p

private def cvqcPrivate2_Field.cvqcPrivate2_render (x p : ℕ) : cvqcPrivate2_Field → Str
  | .tag bit => [bit]
  | .wire c next => encNat (cvqcPrivate2_fieldNumber x p c + next.toNat)

private def cvqcPrivate2_fields (b : Bool) : List cvqcPrivate2_Field :=
  if b then
    [.tag false, .wire .previous false, .tag true, .wire .ticket false, .wire .previous false,
      .wire .previous true, .tag false, .wire .previous false, .tag false, .wire .previous true]
  else
    [.tag false, .wire .ticket false, .tag true, .wire .ticket false, .wire .previous false,
      .wire .previous true, .tag false, .wire .ticket false]

private theorem cvqcPrivate2_fields_length (b : Bool) : (cvqcPrivate2_fields b).length ≤ 10 := by cases b <;> decide

private theorem cvqcPrivate2_fields_render (b : Bool) (x p : ℕ) :
    (cvqcPrivate2_fields b).flatMap (cvqcPrivate2_Field.cvqcPrivate2_render x p) = encodeWord (compareBitGates x p (p + 1) b) := by
  cases b <;> simp [cvqcPrivate2_fields, encodeWord, encodeGate, cvqcPrivate2_Field.cvqcPrivate2_render, cvqcPrivate2_fieldNumber, compareBitGates,
    Bool.toNat, List.append_assoc]

private inductive cvqcPrivate2_Stack where
  | threshold | ticket | previous | scratch | reversed | output
  deriving DecidableEq

private instance cvqcPrivate2_instFintypeStack : Fintype cvqcPrivate2_Stack where
  elems := {.threshold, .ticket, .previous, .scratch, .reversed, .output}
  complete k := by cases k <;> decide

private def cvqcPrivate2_counterStack : cvqcPrivate2_Counter → cvqcPrivate2_Stack
  | .ticket => .ticket
  | .previous => .previous

private inductive cvqcPrivate2_Label where
  | read | readInterval | restoreThreshold | prefix
  | field (bit : Bool) (stage : Fin 11)
  | copy (bit : Bool) (stage : Fin 11) (counter : cvqcPrivate2_Counter)
  | restore (bit : Bool) (stage : Fin 11) (counter : cvqcPrivate2_Counter)
  | finishTicket | resetTicket | loadUpper | saveUpperCount | finishTail
  | drainTicket | finishPrevious | finishOutput
  deriving DecidableEq, Fintype

private def cvqcPrivate2_advance (j : Fin 11) : Fin 11 := j + 1

private theorem cvqcPrivate2_advance_val (j : Fin 11) (h : j.val < 10) :
    (cvqcPrivate2_advance j).val = j.val + 1 := by
  change (j.val + 1) % 11 = j.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private def cvqcPrivate2_readWrites (b : Bool) : List (cvqcPrivate2_Stack × Bool) := [(.scratch, b), (.previous, true)]
private def cvqcPrivate2_copyWrites : List (cvqcPrivate2_Stack × Bool) := [(.scratch, true), (.reversed, true)]
private def cvqcPrivate2_prefixAdvance : List (cvqcPrivate2_Stack × Bool) := [(.ticket, true), (.previous, true)]
private def cvqcPrivate2_writeExtra (next : Bool) : List (cvqcPrivate2_Stack × Bool) := if next then [(.reversed, true)] else []
private def cvqcPrivate2_intervalReadWrites (lo hi : Bool) : List (cvqcPrivate2_Stack × Bool) :=
  [(.scratch, lo), (.output, hi), (.previous, true)]
private def cvqcPrivate2_intervalReadStop : Stmt cvqcPrivate2_Stack cvqcPrivate2_Label :=
  write [(.output, false)] (jump .restoreThreshold)
private def cvqcPrivate2_upperWrites (bit : Bool) : List (cvqcPrivate2_Stack × Bool) := [(.threshold, bit), (.scratch, true)]

private def cvqcPrivate2_program : cvqcPrivate2_Label → Stmt cvqcPrivate2_Stack cvqcPrivate2_Label
  | .read => sweep .threshold cvqcPrivate2_readWrites .read (jump .restoreThreshold)
  | .readInterval => onPop .threshold (fun lo =>
      onPop .threshold (fun hi => write (cvqcPrivate2_intervalReadWrites lo hi) (jump .readInterval))
        cvqcPrivate2_intervalReadStop) cvqcPrivate2_intervalReadStop
  | .restoreThreshold => sweep .scratch (fun bit => [(.threshold, bit)]) .restoreThreshold (jump .prefix)
  | .prefix => onPop .threshold (fun bit => jump (.field bit 0)) (jump .finishTicket)
  | .field b j =>
    match (cvqcPrivate2_fields b)[j.val]? with
    | none => write cvqcPrivate2_prefixAdvance (jump .prefix)
    | some (.tag tag) => write [(.reversed, tag)] (jump (.field b (cvqcPrivate2_advance j)))
    | some (.wire c next) => write (cvqcPrivate2_writeExtra next) (jump (.copy b j c))
  | .copy b j c => sweep (cvqcPrivate2_counterStack c) (fun _ => cvqcPrivate2_copyWrites) (.copy b j c)
      (write [(.reversed, false)] (jump (.restore b j c)))
  | .restore b j c => sweep .scratch (fun bit => [(cvqcPrivate2_counterStack c, bit)]) (.restore b j c)
      (jump (.field b (cvqcPrivate2_advance j)))
  | .finishTicket => onPop .output
      (fun marker => jump (if marker then .finishTail else .resetTicket)) (jump .drainTicket)
  | .resetTicket => sweep .ticket (fun _ => []) .resetTicket (jump .loadUpper)
  | .loadUpper => sweep .output cvqcPrivate2_upperWrites .loadUpper
      (write [(.previous, true)] (jump .saveUpperCount))
  | .saveUpperCount => sweep .scratch (fun _ => [(.output, true)]) .saveUpperCount
      (write [(.output, true)] (jump .prefix))
  | .finishTail => sweep .output (fun bit => [(.ticket, bit)]) .finishTail (jump (.field false 0))
  | .drainTicket => sweep .ticket (fun _ => []) .drainTicket (jump .finishPrevious)
  | .finishPrevious => sweep .previous (fun _ => []) .finishPrevious (jump .finishOutput)
  | .finishOutput => sweep .reversed (fun bit => [(.output, bit)]) .finishOutput .halt

private abbrev cvqcPrivate2_Config := Cfg cvqcPrivate2_Stack cvqcPrivate2_Label
private abbrev cvqcPrivate2_Run (a b : cvqcPrivate2_Config) (n : ℕ) := EvalsToInTime (TM2.step cvqcPrivate2_program) a (some b) n

private def cvqcPrivate2_store (bits ticket previous scratch reversed output : Str) : Stacks cvqcPrivate2_Stack
  | .threshold => bits
  | .ticket => ticket
  | .previous => previous
  | .scratch => scratch
  | .reversed => reversed
  | .output => output

private def cvqcPrivate2_live (bits : Str) (x p : ℕ) (rev : Str) (pending : Str := []) : Stacks cvqcPrivate2_Stack :=
  cvqcPrivate2_store bits (unary x) (unary p) [] rev pending

private def cvqcPrivate2_wireScratch (c : cvqcPrivate2_Counter) (bits : Str) (x p : ℕ) (rev pending : Str) : Stacks cvqcPrivate2_Stack :=
  let n := cvqcPrivate2_fieldNumber x p c
  let S := cvqcPrivate2_live bits x p rev pending
  Function.update (Function.update S (cvqcPrivate2_counterStack c) []) .scratch (unary n)

private theorem cvqcPrivate2_counter_value (c : cvqcPrivate2_Counter) (bits : Str) (x p : ℕ) (rev pending : Str) :
    cvqcPrivate2_live bits x p rev pending (cvqcPrivate2_counterStack c) = unary (cvqcPrivate2_fieldNumber x p c) := by cases c <;> rfl

@[simp] private theorem cvqcPrivate2_unary_zero : unary 0 = [] := rfl

private theorem cvqcPrivate2_unary_length (n : ℕ) : (unary n).length = n := by simp [unary]

private theorem cvqcPrivate2_unary_append (x y : ℕ) : unary (x + y) = unary x ++ unary y := by
  exact List.replicate_add x y true

private theorem cvqcPrivate2_unary_reverse (n : ℕ) : (unary n).reverse = unary n := by simp [unary]

private theorem cvqcPrivate2_flatMap_unary_push (bits : Str) :
    (bits.flatMap fun _ => [true]) = unary bits.length := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    change true :: (bits.flatMap fun _ => [true]) = true :: unary bits.length
    rw [ih]

private theorem cvqcPrivate2_wireScratch_restore (c : cvqcPrivate2_Counter) (bits : Str) (x p : ℕ) (rev pending : Str) :
    Function.update (Function.update (cvqcPrivate2_wireScratch c bits x p rev pending) .scratch []) (cvqcPrivate2_counterStack c)
      ((cvqcPrivate2_wireScratch c bits x p rev pending .scratch).reverse ++
        cvqcPrivate2_wireScratch c bits x p rev pending (cvqcPrivate2_counterStack c)) = cvqcPrivate2_live bits x p rev pending := by
  funext k
  cases c <;> cases k <;> simp [cvqcPrivate2_wireScratch, cvqcPrivate2_live, cvqcPrivate2_store, cvqcPrivate2_counterStack, cvqcPrivate2_fieldNumber, cvqcPrivate2_unary_reverse]

private def cvqcPrivate2_runCopy (b : Bool) (j : Fin 11) (c : cvqcPrivate2_Counter) (bits : Str) (x p : ℕ) (rev pending : Str) :
    cvqcPrivate2_Run (cfg (.copy b j c) (cvqcPrivate2_live bits x p rev pending))
      (cfg (.restore b j c) (cvqcPrivate2_wireScratch c bits x p
        (false :: (unary (cvqcPrivate2_fieldNumber x p c) ++ rev)) pending)) (cvqcPrivate2_fieldNumber x p c + 1) := by
  let S := cvqcPrivate2_live bits x p rev pending
  let source := cvqcPrivate2_counterStack c
  have hRun := sweepExecution cvqcPrivate2_program source (fun _ => cvqcPrivate2_copyWrites) (.copy b j c)
    (write [(.reversed, false)] (jump (.restore b j c))) rfl (by
      intro bit s hs
      have hMem : s = (.scratch, true) ∨ s = (.reversed, true) := by simpa [cvqcPrivate2_copyWrites] using hs
      rcases hMem with rfl | rfl <;> cases c <;> decide) S
  have hStore : deposit ((S source).flatMap fun _ => cvqcPrivate2_copyWrites) (Function.update S source []) =
      cvqcPrivate2_wireScratch c bits x p ((unary (cvqcPrivate2_fieldNumber x p c)) ++ rev) pending := by
    funext k
    rw [deposit_flatMap_apply]
    cases c <;> cases k <;> simp [S, source, cvqcPrivate2_wireScratch, cvqcPrivate2_counterStack, cvqcPrivate2_copyWrites, cvqcPrivate2_live,
      cvqcPrivate2_store, cvqcPrivate2_fieldNumber, cvqcPrivate2_flatMap_unary_push, cvqcPrivate2_unary_length, cvqcPrivate2_unary_reverse, List.flatMap_eq_nil_iff]
  rw [hStore, stepAux_write, stepAux_jump] at hRun
  have hFinal : deposit [(cvqcPrivate2_Stack.reversed, false)] (cvqcPrivate2_wireScratch c bits x p
      (unary (cvqcPrivate2_fieldNumber x p c) ++ rev) pending) =
      cvqcPrivate2_wireScratch c bits x p (false :: (unary (cvqcPrivate2_fieldNumber x p c) ++ rev)) pending := by
    funext k
    cases c <;> cases k <;> rfl
  rw [hFinal] at hRun
  simpa [S, source, cvqcPrivate2_counter_value, cvqcPrivate2_unary_length] using hRun

private def cvqcPrivate2_runRestore (b : Bool) (j : Fin 11) (c : cvqcPrivate2_Counter) (bits : Str) (x p : ℕ) (rev pending : Str) :
    cvqcPrivate2_Run (cfg (.restore b j c) (cvqcPrivate2_wireScratch c bits x p rev pending))
      (cfg (.field b (cvqcPrivate2_advance j)) (cvqcPrivate2_live bits x p rev pending)) (cvqcPrivate2_fieldNumber x p c + 1) := by
  have hRun := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.scratch (cvqcPrivate2_counterStack c) (.restore b j c)
    (jump (.field b (cvqcPrivate2_advance j))) rfl (by cases c <;> decide) (cvqcPrivate2_wireScratch c bits x p rev pending)
  rw [cvqcPrivate2_wireScratch_restore, stepAux_jump] at hRun
  simpa [cvqcPrivate2_wireScratch, cvqcPrivate2_unary_length] using hRun

private def cvqcPrivate2_fieldBudget (cap : ℕ) : ℕ := 2 * cap + 3

private def cvqcPrivate2_runField (b : Bool) (j : Fin 11) (f : cvqcPrivate2_Field) (hf : (cvqcPrivate2_fields b)[j.val]? = some f)
    (bits : Str) (x p : ℕ) (rev pending : Str) (cap : ℕ) (hx : x ≤ cap) (hp : p ≤ cap) :
    cvqcPrivate2_Run (cfg (.field b j) (cvqcPrivate2_live bits x p rev pending))
      (cfg (.field b (cvqcPrivate2_advance j)) (cvqcPrivate2_live bits x p ((f.cvqcPrivate2_render x p).reverse ++ rev) pending))
      (cvqcPrivate2_fieldBudget cap) := by
  cases f with
  | tag bit =>
    have hStep : cvqcPrivate2_Run (cfg (.field b j) (cvqcPrivate2_live bits x p rev pending))
        (cfg (.field b (cvqcPrivate2_advance j)) (cvqcPrivate2_live bits x p (bit :: rev) pending)) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate2_program (.field b j)) none _) = _
      rw [cvqcPrivate2_program, hf, stepAux_write, stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    exact weaken hStep (by unfold cvqcPrivate2_fieldBudget; omega)
  | wire c next =>
    let acc := if next then true :: rev else rev
    let n := cvqcPrivate2_fieldNumber x p c
    have hn : n ≤ cap := by cases c <;> assumption
    have hEnter : cvqcPrivate2_Run (cfg (.field b j) (cvqcPrivate2_live bits x p rev pending))
        (cfg (.copy b j c) (cvqcPrivate2_live bits x p acc pending)) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate2_program (.field b j)) none _) = _
      rw [cvqcPrivate2_program, hf, stepAux_write, stepAux_jump]
      congr 2
      funext k
      cases next <;> cases k <;> rfl
    have hRun := thenRun hEnter (thenRun (cvqcPrivate2_runCopy b j c bits x p acc pending)
      (cvqcPrivate2_runRestore b j c bits x p (false :: (unary n ++ acc)) pending))
    have hOut : (cvqcPrivate2_Field.cvqcPrivate2_render x p (.wire c next)).reverse ++ rev =
        false :: (unary n ++ acc) := by
      change (encNat (n + next.toNat)).reverse ++ rev = _
      change (unary (n + next.toNat) ++ [false]).reverse ++ rev = _
      rw [List.reverse_append, cvqcPrivate2_unary_reverse, cvqcPrivate2_unary_append]
      have hAcc : unary next.toNat ++ rev = acc := by cases next <;> rfl
      simp only [List.reverse_singleton, List.cons_append, List.nil_append, List.append_assoc, hAcc]
    rw [hOut]
    exact weaken hRun (by unfold cvqcPrivate2_fieldBudget; omega)

private def cvqcPrivate2_runFields (b : Bool) (j : Fin 11) (todo : List cvqcPrivate2_Field)
    (hTodo : (cvqcPrivate2_fields b).drop j.val = todo)
    (bits : Str) (x p : ℕ) (rev pending : Str) (cap : ℕ) (hx : x ≤ cap) (hp : p ≤ cap) :
    cvqcPrivate2_Run (cfg (.field b j) (cvqcPrivate2_live bits x p rev pending))
      (cfg .prefix (cvqcPrivate2_live bits (x + 1) (p + 1)
        ((todo.flatMap (cvqcPrivate2_Field.cvqcPrivate2_render x p)).reverse ++ rev) pending))
      (todo.length * cvqcPrivate2_fieldBudget cap + 1) := by
  induction todo generalizing j rev with
  | nil =>
    have hField : (cvqcPrivate2_fields b)[j.val]? = none := by rw [← List.head?_drop, hTodo]; rfl
    simp only [List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul,
      Nat.zero_add]
    apply oneStep
    change some (stepAux (cvqcPrivate2_program (.field b j)) none _) = _
    rw [cvqcPrivate2_program, hField, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  | cons f rest ih =>
    have hField : (cvqcPrivate2_fields b)[j.val]? = some f := by rw [← List.head?_drop, hTodo]; rfl
    have hLt : j.val < 10 :=
      (List.getElem?_eq_some_iff.mp hField).choose.trans_le (cvqcPrivate2_fields_length b)
    have hRest : (cvqcPrivate2_fields b).drop (cvqcPrivate2_advance j).val = rest := by
      rw [cvqcPrivate2_advance_val j hLt, ← List.drop_drop, hTodo]
      rfl
    have hHead := cvqcPrivate2_runField b j f hField bits x p rev pending cap hx hp
    have hTail := ih (cvqcPrivate2_advance j) hRest ((f.cvqcPrivate2_render x p).reverse ++ rev)
    have hRun := thenRun hHead hTail
    simp only [List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    exact weaken hRun (by omega)

private def cvqcPrivate2_encodePrefix (width start : ℕ) (bits : Str) : Str :=
  encodeWord (comparePrefixGates width start bits)

/-- The fixed-width comparator serialization on an arbitrary little-endian threshold. -/
def encodeComparator (bits : Str) : Str := cvqcPrivate2_encodePrefix bits.length 0 bits

theorem encodeComparator_eq (bits : Str) :
    encodeComparator bits = encodeWord (comparePrefixGates bits.length 0 bits) := rfl

private theorem cvqcPrivate2_encodePrefix_cons (width start : ℕ) (bit : Bool) (bits : Str) :
    cvqcPrivate2_encodePrefix width start (bit :: bits) =
      encodeWord (compareBitGates start (width + start) (width + start + 1) bit) ++
        cvqcPrivate2_encodePrefix width (start + 1) bits := List.flatMap_append

private def cvqcPrivate2_prefixBudget (cap : ℕ) : ℕ := 10 * cvqcPrivate2_fieldBudget cap + 2

private def cvqcPrivate2_runPrefix (bits : Str) (width start : ℕ) (rev : Str) (cap : ℕ)
    (hCap : width + start + bits.length ≤ cap) (pending : Str := []) :
    cvqcPrivate2_Run (cfg .prefix (cvqcPrivate2_live bits start (width + start) rev pending))
      (cfg .finishTicket (cvqcPrivate2_live [] (start + bits.length) (width + start + bits.length)
        ((cvqcPrivate2_encodePrefix width start bits).reverse ++ rev) pending)) (bits.length * cvqcPrivate2_prefixBudget cap + 1) := by
  induction bits generalizing start rev with
  | nil =>
    simp only [cvqcPrivate2_encodePrefix, comparePrefixGates, encodeWord, List.flatMap_nil, List.reverse_nil,
      List.nil_append, List.length_nil, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    apply oneStep
    change some (stepAux (cvqcPrivate2_program .prefix) none _) = _
    rw [cvqcPrivate2_program, stepAux_onPop]
    rfl
  | cons b bits ih =>
    have hEnter : cvqcPrivate2_Run (cfg .prefix (cvqcPrivate2_live (b :: bits) start (width + start) rev pending))
        (cfg (.field b 0) (cvqcPrivate2_live bits start (width + start) rev pending)) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate2_program .prefix) none _) = _
      rw [cvqcPrivate2_program, stepAux_onPop]
      change some (stepAux (jump (cvqcPrivate2_Label.field b 0)) (some b) _) = _
      rw [stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    simp only [List.length_cons] at hCap
    have hFields := cvqcPrivate2_runFields b 0 (cvqcPrivate2_fields b) rfl bits start (width + start) rev pending cap
      (by omega) (by omega)
    rw [cvqcPrivate2_fields_render] at hFields
    let head := encodeWord (compareBitGates start (width + start) (width + start + 1) b)
    have hFields' : cvqcPrivate2_Run (cfg (.field b 0) (cvqcPrivate2_live bits start (width + start) rev pending))
        (cfg .prefix (cvqcPrivate2_live bits (start + 1) (width + (start + 1)) (head.reverse ++ rev) pending))
        ((cvqcPrivate2_fields b).length * cvqcPrivate2_fieldBudget cap + 1) := by
      simpa only [head, Nat.add_assoc] using hFields
    have hTail := ih (start + 1) (head.reverse ++ rev) (by omega)
    have hRun := thenRun (thenRun hEnter hFields') hTail
    simp only [List.length_cons, cvqcPrivate2_encodePrefix_cons, List.reverse_append, List.append_assoc, Nat.add_mul,
      Nat.one_mul]
    rw [show start + (bits.length + 1) = start + 1 + bits.length by omega,
      show width + start + (bits.length + 1) = width + (start + 1) + bits.length by omega]
    have hBudget := Nat.mul_le_mul_right (cvqcPrivate2_fieldBudget cap) (cvqcPrivate2_fields_length b)
    exact weaken hRun (by unfold cvqcPrivate2_prefixBudget; omega)

private def cvqcPrivate2_initial (bits : Str) : cvqcPrivate2_Config := cfg .read (cvqcPrivate2_store bits [] [] [] [] [])

private def cvqcPrivate2_readInput (bits : Str) :
    cvqcPrivate2_Run (cvqcPrivate2_initial bits) (cfg .prefix (cvqcPrivate2_live bits 0 bits.length [])) (2 * (bits.length + 1)) := by
  let S := cvqcPrivate2_store bits [] [] [] [] []
  let S' := cvqcPrivate2_store [] [] (unary bits.length) bits.reverse [] []
  have hRead := sweepExecution cvqcPrivate2_program cvqcPrivate2_Stack.threshold cvqcPrivate2_readWrites .read
    (jump .restoreThreshold) rfl (by
      intro bit lt hMem
      have he : lt = (.scratch, bit) ∨ lt = (.previous, true) := by simpa [cvqcPrivate2_readWrites] using hMem
      rcases he with rfl | rfl
      · change cvqcPrivate2_Stack.scratch ≠ cvqcPrivate2_Stack.threshold
        decide
      · decide) S
  have hStore : deposit ((S .threshold).flatMap cvqcPrivate2_readWrites) (Function.update S .threshold []) = S' := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S, S', cvqcPrivate2_store, cvqcPrivate2_readWrites, cvqcPrivate2_flatMap_unary_push, cvqcPrivate2_unary_reverse,
      List.flatMap_eq_nil_iff]
  rw [hStore, stepAux_jump] at hRead
  have hRestore := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.scratch cvqcPrivate2_Stack.threshold .restoreThreshold
    (jump .prefix) rfl (by decide) S'
  rw [stepAux_jump] at hRestore
  have hFinal : Function.update (Function.update S' .scratch []) .threshold
      ((S' .scratch).reverse ++ S' .threshold) = cvqcPrivate2_live bits 0 bits.length [] := by
    funext k
    cases k <;> simp [S', cvqcPrivate2_live, cvqcPrivate2_store, unary]
  rw [hFinal] at hRestore
  simpa [S, S', cvqcPrivate2_store, cvqcPrivate2_initial, two_mul] using thenRun hRead hRestore

private def cvqcPrivate2_final (out : Str) : cvqcPrivate2_Config := ⟨none, none, cvqcPrivate2_store [] [] [] [] [] out⟩

private def cvqcPrivate2_runFinish (x p : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg .finishTicket (cvqcPrivate2_live [] x p rev)) (cvqcPrivate2_final rev.reverse)
      (1 + ((x + 1) + (p + 1) + (rev.length + 1))) := by
  let S := cvqcPrivate2_live [] x p rev
  let S' := cvqcPrivate2_store [] [] (unary p) [] rev []
  let S'' := cvqcPrivate2_store [] [] [] [] rev []
  have hInit : cvqcPrivate2_Run (cfg .finishTicket S) (cfg .drainTicket S) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate2_program .finishTicket) none _) = _
    rw [cvqcPrivate2_program, stepAux_onPop]
    rfl
  have hFirst := discardExecution cvqcPrivate2_program cvqcPrivate2_Stack.ticket .drainTicket (jump .finishPrevious) rfl S
  have hL : Function.update S .ticket [] = S' := by
    funext k
    cases k <;> rfl
  rw [hL, stepAux_jump] at hFirst
  have hSecond := discardExecution cvqcPrivate2_program cvqcPrivate2_Stack.previous .finishPrevious (jump .finishOutput) rfl S'
  have hP : Function.update S' .previous [] = S'' := by
    funext k
    cases k <;> rfl
  rw [hP, stepAux_jump] at hSecond
  have hLast := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.reversed cvqcPrivate2_Stack.output .finishOutput .halt rfl
    (by decide) S''
  have hEnd : Function.update (Function.update S'' .reversed []) .output
      ((S'' .reversed).reverse ++ S'' .output) = cvqcPrivate2_store [] [] [] [] [] rev.reverse := by
    funext k
    cases k <;> simp [S'', cvqcPrivate2_store]
  rw [hEnd] at hLast
  simpa [S, S', S'', cvqcPrivate2_store, cvqcPrivate2_live, cvqcPrivate2_unary_length, cvqcPrivate2_final] using
    thenRun hInit (thenRun (thenRun hFirst hSecond) hLast)

private theorem cvqcPrivate2_encodeGate_length_le (n : ℕ) (g : ReversibleBitGate)
    (hg : ∀ i ∈ g.wires, i ≤ n) : (encodeGate g).length ≤ 3 * n + 4 := by
  cases g with
  | flip t =>
    have ht := hg t (by simp [ReversibleBitGate.wires])
    simp [encodeGate, encNat]
    omega
  | toffoli a b t =>
    have ha := hg a (by simp [ReversibleBitGate.wires])
    have hb := hg b (by simp [ReversibleBitGate.wires])
    have ht := hg t (by simp [ReversibleBitGate.wires])
    simp [encodeGate, encNat]
    omega

private theorem cvqcPrivate2_encodeWord_length_le (n : ℕ) (word : List ReversibleBitGate)
    (h : ∀ g ∈ word, ∀ i ∈ g.wires, i ≤ n) : (encodeWord word).length ≤ word.length * (3 * n + 4) := by
  induction word with
  | nil => simp [encodeWord]
  | cons g gs ih =>
    have hg := cvqcPrivate2_encodeGate_length_le n g (h g List.mem_cons_self)
    have hTail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    change (encodeGate g ++ encodeWord gs).length ≤ (gs.length + 1) * (3 * n + 4)
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    omega

/-- The serialized comparator has quadratic length, including its unary wire fields. -/
theorem encodeComparator_length (bits : Str) :
    (encodeComparator bits).length ≤ (4 * bits.length) * (6 * bits.length + 4) := by
  let n := bits.length
  let word := comparePrefixGates n 0 bits
  have hWire : ∀ g ∈ word, ∀ j ∈ g.wires, j ≤ 2 * n :=
    comparePrefixGates_wires _ _ _ (by simp [n])
  have hWord := comparePrefixGates_length n 0 bits
  have hBound := (cvqcPrivate2_encodeWord_length_le _ _ hWire).trans
    (Nat.mul_le_mul_right (3 * (2 * n) + 4) hWord)
  change (encodeWord word).length ≤ (4 * n) * (6 * n + 4)
  rw [show 3 * (2 * n) + 4 = 6 * n + 4 by omega] at hBound
  exact hBound

private def cvqcPrivate2_machineRun (bits : Str) :
    cvqcPrivate2_Run (cvqcPrivate2_initial bits) (cvqcPrivate2_final (encodeComparator bits)) (100 * (bits.length + 1) ^ 2) := by
  let n := bits.length
  let rev := (encodeComparator bits).reverse
  have hRead := cvqcPrivate2_readInput bits
  have hPrefix := cvqcPrivate2_runPrefix bits n 0 [] (2 * n) (by omega)
  have hPrefix' : cvqcPrivate2_Run (cfg .prefix (cvqcPrivate2_live bits 0 n []))
      (cfg .finishTicket (cvqcPrivate2_live [] n (n + n) rev)) (n * cvqcPrivate2_prefixBudget (2 * n) + 1) := by
    simpa [n, rev, encodeComparator] using hPrefix
  have hFinish := cvqcPrivate2_runFinish n (n + n) rev
  have hRun := thenRun (thenRun hRead hPrefix') hFinish
  have hCode := encodeComparator_length bits
  have hTime : 2 * (bits.length + 1) + (n * cvqcPrivate2_prefixBudget (2 * n) + 1) +
      (1 + ((n + 1) + (n + n + 1) + (rev.length + 1))) ≤ 100 * (bits.length + 1) ^ 2 := by
    simp only [cvqcPrivate2_prefixBudget, cvqcPrivate2_fieldBudget, rev, n, List.length_reverse]
    nlinarith
  have hOut : rev.reverse = encodeComparator bits := List.reverse_reverse _
  rw [hOut] at hRun
  exact weaken hRun hTime

/-- The finite-stack machine that emits the serialized comparator gates. -/
def comparatorMachine : FinTM2 where
  K := cvqcPrivate2_Stack
  Γ _ := Bool
  k₀ := .threshold
  k₁ := .output
  Λ := cvqcPrivate2_Label
  main := .read
  σ := Option Bool
  initialState := none
  m := cvqcPrivate2_program

private theorem cvqcPrivate2_init_machine (bits : Str) : initList comparatorMachine bits = cvqcPrivate2_initial bits := by
  change (⟨some cvqcPrivate2_Label.read, none, (initList comparatorMachine bits).stk⟩ : cvqcPrivate2_Config) =
    ⟨some cvqcPrivate2_Label.read, none, cvqcPrivate2_store bits [] [] [] [] []⟩
  congr 1
  funext k
  cases k <;> rfl

private theorem cvqcPrivate2_halt_machine (out : Str) : haltList comparatorMachine out = cvqcPrivate2_final out := by
  change (⟨none, none, (haltList comparatorMachine out).stk⟩ : cvqcPrivate2_Config) =
    ⟨none, none, cvqcPrivate2_store [] [] [] [] [] out⟩
  congr 1
  funext k
  cases k <;> rfl

/-- A direct polynomial-time witness for comparator serialization on every threshold. -/
noncomputable def comparatorComputation :
    TM2ComputableInPolyTime (id : Str → Str) id encodeComparator where
  tm := comparatorMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 100 * (Polynomial.X + 1) ^ 2
  outputsFun bits := by
    change cvqcPrivate2_Run (initList comparatorMachine (bits.map id))
      (haltList comparatorMachine ((encodeComparator bits).map id))
      ((100 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval bits.length)
    simpa [id, cvqcPrivate2_init_machine, cvqcPrivate2_halt_machine] using cvqcPrivate2_machineRun bits

theorem encodeComparator_polytime : PolyTimeComputable encodeComparator :=
  ⟨comparatorComputation⟩

/-- Enter the comparator loop with a preloaded threshold and unary wire counters. -/
def prefixInput (bits : Str) (width start : ℕ) (acc : Str) : comparatorMachine.Cfg :=
  cfg .prefix (cvqcPrivate2_live bits start (width + start) acc)

/-- The state after the loop, before cleanup, retaining both advanced counters. -/
def prefixOutput (bits : Str) (width start : ℕ) (acc : Str) : comparatorMachine.Cfg :=
  cfg .finishTicket (cvqcPrivate2_live [] (start + bits.length) (width + start + bits.length)
    ((encodeWord (comparePrefixGates width start bits)).reverse ++ acc))

/-- The prefix loop also has a bounded execution from preloaded counters. The same loop
can be reused when an interval places its second comparator on a different scratch block. -/
def prefixExecution (bits : Str) (width start : ℕ) (acc : Str) (cap : ℕ)
    (hCap : width + start + bits.length ≤ cap) :
    EvalsToInTime comparatorMachine.step (prefixInput bits width start acc)
      (some (prefixOutput bits width start acc)) (bits.length * (20 * cap + 32) + 1) := by
  change cvqcPrivate2_Run (prefixInput bits width start acc) (prefixOutput bits width start acc) _
  rw [show 20 * cap + 32 = cvqcPrivate2_prefixBudget cap by unfold cvqcPrivate2_prefixBudget cvqcPrivate2_fieldBudget; omega]
  exact cvqcPrivate2_runPrefix bits width start acc cap hCap

/-- Moving the scratch block of a comparator only changes its initial scratch index. -/
theorem comparePrefixGates_shift (width shift start : ℕ) (bits : Str)
    (hwidth : start + bits.length ≤ width) :
    (comparePrefixGates width start bits).map
        (ReversibleBitGate.relabel (shiftComparisonScratch width shift)) =
      comparePrefixGates (width + shift) start bits := by
  induction bits generalizing start with
  | nil => rfl
  | cons b bits ih =>
    have hLength : (b :: bits).length = bits.length + 1 := rfl
    have hx : start < width := by omega
    have hp : ¬ width + start < width := by omega
    have ho : ¬ width + start + 1 < width := by omega
    have hPrevious : width + start + shift = width + shift + start := by omega
    have hNext : width + start + 1 + shift = width + shift + start + 1 := by omega
    simp only [comparePrefixGates, List.map_append, ih (start + 1) (by omega)]
    cases b <;> simp [compareBitGates, ReversibleBitGate.relabel, shiftComparisonScratch, hx, hp, ho,
      hPrevious, hNext]

private def cvqcPrivate2_intervalTail (w : ℕ) : List ReversibleBitGate :=
  [.flip (2 * w), .toffoli (2 * w) (3 * w + 1) (3 * w + 2), .flip (2 * w)]

/-- Serialize the lower comparator, the upper comparator on a separate scratch block,
and the three instructions that combine the comparison flags. -/
def encodeInterval (lower upper : Str) : Str :=
  let w := lower.length
  encodeComparator lower ++ cvqcPrivate2_encodePrefix (2 * w + 1) 0 upper ++
    encodeWord (cvqcPrivate2_intervalTail w)

theorem encodeInterval_eq (lower upper : Str) (hWidth : upper.length = lower.length) :
    encodeInterval lower upper = encodeWord (intervalFlagGates lower.length lower upper) := by
  have h := comparePrefixGates_shift lower.length (lower.length + 1) 0 upper (by simp [hWidth])
  have hScratch : lower.length + (lower.length + 1) = 2 * lower.length + 1 := by omega
  rw [hScratch] at h
  simp only [encodeInterval, encodeComparator_eq, intervalFlagGates, cvqcPrivate2_intervalTail, h, encodeWord,
    List.flatMap_append, cvqcPrivate2_encodePrefix]

theorem encodeInterval_length (lower upper : Str) (hWidth : upper.length = lower.length) :
    (encodeInterval lower upper).length ≤ (8 * lower.length + 3) * (9 * lower.length + 10) := by
  let w := lower.length
  rw [encodeInterval_eq lower upper hWidth]
  have hWires := intervalFlagGates_wires w lower upper (by simp [w]) (by simp [w, hWidth])
  have hWord := intervalFlagGates_length w lower upper
  have hWidth' : upper.length = w := hWidth
  have hCount : (intervalFlagGates w lower upper).length ≤ 8 * w + 3 := by
    rw [hWidth'] at hWord
    omega
  have hField : 3 * (3 * w + 2) + 4 = 9 * w + 10 := by omega
  exact (cvqcPrivate2_encodeWord_length_le _ _ hWires).trans
    (by rw [hField]; exact Nat.mul_le_mul_right _ hCount)

/-- Present equal-width thresholds as alternating lower and upper bits. -/
def intervalInput : Str → Str → Str
  | lo :: lower, hi :: upper => lo :: hi :: intervalInput lower upper
  | _, _ => []

/-- Split alternating lower and upper bits, dropping an incomplete last pair. -/
def splitThresholds : Str → Str × Str
  | lo :: hi :: rest => (lo :: (splitThresholds rest).1, hi :: (splitThresholds rest).2)
  | _ => ([], [])

theorem splitThresholds_intervalInput (lower upper : Str) (h : lower.length = upper.length) :
    splitThresholds (intervalInput lower upper) = (lower, upper) := by
  induction lower generalizing upper with
  | nil => cases upper <;> simp_all [intervalInput, splitThresholds]
  | cons lo lower ih =>
    cases upper with
    | nil => simp at h
    | cons hi upper =>
      have hTail : lower.length = upper.length := by simpa using h
      simp [intervalInput, splitThresholds, ih upper hTail]

private theorem cvqcPrivate2_splitThresholds_lengths (input : Str) :
    (splitThresholds input).1.length = (splitThresholds input).2.length ∧
      (splitThresholds input).1.length ≤ input.length := by
  cases input with
  | nil => simp [splitThresholds]
  | cons lo tail =>
    cases tail with
    | nil => simp [splitThresholds]
    | cons hi rest =>
      have h := cvqcPrivate2_splitThresholds_lengths rest
      simp only [splitThresholds, List.length_cons]
      omega

private def cvqcPrivate2_pairStore (input loRev hiRev : Str) (w : ℕ) : Stacks cvqcPrivate2_Stack :=
  cvqcPrivate2_store input [] (unary w) loRev [] hiRev

private def cvqcPrivate2_readPairs (input loRev hiRev : Str) (w : ℕ) :
    let lower := (splitThresholds input).1
    let upper := (splitThresholds input).2
    cvqcPrivate2_Run (cfg .readInterval (cvqcPrivate2_pairStore input loRev hiRev w))
      (cfg .restoreThreshold (cvqcPrivate2_pairStore [] (lower.reverse ++ loRev)
        (false :: (upper.reverse ++ hiRev)) (w + lower.length))) (lower.length + 1) := by
  dsimp only
  induction input using List.twoStepInduction generalizing loRev hiRev w with
  | nil =>
    simp only [splitThresholds, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    apply oneStep
    change some (stepAux (cvqcPrivate2_program .readInterval) none _) = _
    rw [cvqcPrivate2_program, stepAux_onPop]
    change some (stepAux cvqcPrivate2_intervalReadStop none (cvqcPrivate2_pairStore [] loRev hiRev w)) = _
    rw [cvqcPrivate2_intervalReadStop, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  | singleton lo =>
    simp only [splitThresholds, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    let S := cvqcPrivate2_pairStore [lo] loRev hiRev w
    apply oneStep
    change some (stepAux (cvqcPrivate2_program .readInterval) none S) = _
    rw [cvqcPrivate2_program, stepAux_onPop]
    change some (stepAux (onPop cvqcPrivate2_Stack.threshold
      (fun hi => write (cvqcPrivate2_intervalReadWrites lo hi) (jump cvqcPrivate2_Label.readInterval))
      cvqcPrivate2_intervalReadStop) (some lo) _) = _
    rw [stepAux_onPop, Function.update_self]
    change some (stepAux cvqcPrivate2_intervalReadStop none (Function.update S .threshold [])) = _
    rw [cvqcPrivate2_intervalReadStop, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  | cons_cons lo hi rest ih _ =>
    let S := cvqcPrivate2_pairStore (lo :: hi :: rest) loRev hiRev w
    have hStep : cvqcPrivate2_Run (cfg .readInterval S)
        (cfg .readInterval (cvqcPrivate2_pairStore rest (lo :: loRev) (hi :: hiRev) (w + 1))) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate2_program .readInterval) none S) = _
      rw [cvqcPrivate2_program, stepAux_onPop]
      change some (stepAux (onPop cvqcPrivate2_Stack.threshold
        (fun hi => write (cvqcPrivate2_intervalReadWrites lo hi) (jump cvqcPrivate2_Label.readInterval))
        cvqcPrivate2_intervalReadStop) (some lo) _) = _
      rw [stepAux_onPop, Function.update_self]
      change some (stepAux (write (cvqcPrivate2_intervalReadWrites lo hi) (jump cvqcPrivate2_Label.readInterval))
        (some hi) (Function.update (Function.update S .threshold _) .threshold rest)) = _
      rw [Function.update_idem, stepAux_write, stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    have hTail := ih (lo :: loRev) (hi :: hiRev) (w + 1)
    have hRun := thenRun hStep hTail
    simp only [splitThresholds, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    rw [show w + ((splitThresholds rest).1.length + 1) = w + 1 + (splitThresholds rest).1.length
      by omega]
    exact weaken hRun (by omega)

private def cvqcPrivate2_initialInterval (input : Str) : cvqcPrivate2_Config := cfg .readInterval (cvqcPrivate2_pairStore input [] [] 0)

private def cvqcPrivate2_readIntervalInput (input : Str) :
    let lower := (splitThresholds input).1
    let upper := (splitThresholds input).2
    cvqcPrivate2_Run (cvqcPrivate2_initialInterval input)
      (cfg .prefix (cvqcPrivate2_live lower 0 lower.length [] (false :: upper.reverse))) (2 * (lower.length + 1)) := by
  let lower := (splitThresholds input).1
  let upper := (splitThresholds input).2
  let S := cvqcPrivate2_pairStore [] lower.reverse (false :: upper.reverse) lower.length
  have hRead : cvqcPrivate2_Run (cvqcPrivate2_initialInterval input) (cfg .restoreThreshold S) (lower.length + 1) := by
    simpa [cvqcPrivate2_initialInterval, S, lower, upper] using cvqcPrivate2_readPairs input [] [] 0
  have hRestore := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.scratch cvqcPrivate2_Stack.threshold .restoreThreshold
    (jump .prefix) rfl (by decide) S
  rw [stepAux_jump] at hRestore
  have hStore : Function.update (Function.update S .scratch []) .threshold
      ((S .scratch).reverse ++ S .threshold) = cvqcPrivate2_live lower 0 lower.length [] (false :: upper.reverse) := by
    funext k
    cases k <;> simp [S, cvqcPrivate2_pairStore, cvqcPrivate2_live, cvqcPrivate2_store, unary]
  rw [hStore] at hRestore
  simpa [S, cvqcPrivate2_pairStore, cvqcPrivate2_store, two_mul] using thenRun hRead hRestore

private def cvqcPrivate2_popMarker (marker : Bool) (x p : ℕ) (rev pending : Str) :
    cvqcPrivate2_Run (cfg .finishTicket (cvqcPrivate2_live [] x p rev (marker :: pending)))
      (cfg (if marker then .finishTail else .resetTicket) (cvqcPrivate2_live [] x p rev pending)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate2_program .finishTicket) none _) = _
  rw [cvqcPrivate2_program, stepAux_onPop]
  change some (stepAux (jump (if marker then cvqcPrivate2_Label.finishTail else cvqcPrivate2_Label.resetTicket))
    (some marker) _) = _
  rw [stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate2_loadUpperPrefix (w : ℕ) (upper rev : Str) :
    cvqcPrivate2_Run (cfg .finishTicket (cvqcPrivate2_live [] w (2 * w) rev (false :: upper.reverse)))
      (cfg .prefix (cvqcPrivate2_live upper 0 (2 * w + 1) rev (true :: unary upper.length)))
      (1 + (w + 1) + (upper.length + 1) + (upper.length + 1)) := by
  let S := cvqcPrivate2_live [] w (2 * w) rev upper.reverse
  let S' := cvqcPrivate2_live [] 0 (2 * w) rev upper.reverse
  let S'' := cvqcPrivate2_store upper [] (unary (2 * w + 1)) (unary upper.length) rev []
  have hPop := cvqcPrivate2_popMarker false w (2 * w) rev upper.reverse
  have hDiscard := discardExecution cvqcPrivate2_program cvqcPrivate2_Stack.ticket .resetTicket (jump .loadUpper) rfl S
  have hReset : Function.update S .ticket [] = S' := by funext k; cases k <;> rfl
  rw [hReset, stepAux_jump] at hDiscard
  have hClear : cvqcPrivate2_Run (cfg .resetTicket S) (cfg .loadUpper S') (w + 1) := by
    simpa [S, cvqcPrivate2_live, cvqcPrivate2_store, cvqcPrivate2_unary_length] using hDiscard
  have hLoad := sweepExecution cvqcPrivate2_program cvqcPrivate2_Stack.output cvqcPrivate2_upperWrites .loadUpper
    (write [(.previous, true)] (jump .saveUpperCount)) rfl (by
      intro bit k hk
      have he : k = (.threshold, bit) ∨ k = (.scratch, true) := by simpa [cvqcPrivate2_upperWrites] using hk
      rcases he with rfl | rfl
      · change cvqcPrivate2_Stack.threshold ≠ cvqcPrivate2_Stack.output
        decide
      · decide) S'
  have hLoaded : deposit ((S' .output).flatMap cvqcPrivate2_upperWrites) (Function.update S' .output []) =
      cvqcPrivate2_store upper [] (unary (2 * w)) (unary upper.length) rev [] := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S', cvqcPrivate2_live, cvqcPrivate2_store, cvqcPrivate2_upperWrites, cvqcPrivate2_flatMap_unary_push, cvqcPrivate2_unary_reverse,
      List.flatMap_eq_nil_iff]
  rw [hLoaded, stepAux_write, stepAux_jump] at hLoad
  have hBump : deposit [(cvqcPrivate2_Stack.previous, true)]
      (cvqcPrivate2_store upper [] (unary (2 * w)) (unary upper.length) rev []) = S'' := by
    funext k
    cases k <;> rfl
  rw [hBump] at hLoad
  have hLoaded' : cvqcPrivate2_Run (cfg .loadUpper S') (cfg .saveUpperCount S'') (upper.length + 1) := by
    simpa [S', cvqcPrivate2_live, cvqcPrivate2_store] using hLoad
  have hSave := sweepExecution cvqcPrivate2_program cvqcPrivate2_Stack.scratch (fun _ => [(cvqcPrivate2_Stack.output, true)])
    .saveUpperCount (write [(.output, true)] (jump .prefix)) rfl (by simp) S''
  have hSaved : deposit ((S'' .scratch).flatMap fun _ => [(cvqcPrivate2_Stack.output, true)])
      (Function.update S'' .scratch []) =
      cvqcPrivate2_live upper 0 (2 * w + 1) rev (unary upper.length) := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S'', cvqcPrivate2_live, cvqcPrivate2_store, cvqcPrivate2_flatMap_unary_push, cvqcPrivate2_unary_length, cvqcPrivate2_unary_reverse,
      List.flatMap_eq_nil_iff]
  rw [hSaved, stepAux_write, stepAux_jump] at hSave
  have hMark : deposit [(cvqcPrivate2_Stack.output, true)] (cvqcPrivate2_live upper 0 (2 * w + 1) rev (unary upper.length)) =
      cvqcPrivate2_live upper 0 (2 * w + 1) rev (true :: unary upper.length) := by funext k; cases k <;> rfl
  rw [hMark] at hSave
  have hSaved' : cvqcPrivate2_Run (cfg .saveUpperCount S'')
      (cfg .prefix (cvqcPrivate2_live upper 0 (2 * w + 1) rev (true :: unary upper.length))) (upper.length + 1) := by
    simpa [S'', cvqcPrivate2_store, cvqcPrivate2_unary_length] using hSave
  exact thenRun (thenRun (thenRun hPop hClear) hLoaded') hSaved'

private def cvqcPrivate2_setupIntervalTail (w : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg .finishTicket (cvqcPrivate2_live [] w (3 * w + 1) rev (true :: unary w)))
      (cfg (.field false 0) (cvqcPrivate2_live [] (2 * w) (3 * w + 1) rev)) (1 + (w + 1)) := by
  let S := cvqcPrivate2_live [] w (3 * w + 1) rev (unary w)
  have hPop := cvqcPrivate2_popMarker true w (3 * w + 1) rev (unary w)
  have hTransfer := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.output cvqcPrivate2_Stack.ticket .finishTail
    (jump (.field false 0)) rfl (by decide) S
  rw [stepAux_jump] at hTransfer
  have hStore : Function.update (Function.update S .output []) .ticket
      ((S .output).reverse ++ S .ticket) = cvqcPrivate2_live [] (2 * w) (3 * w + 1) rev := by
    funext k
    cases k <;> simp [S, cvqcPrivate2_live, cvqcPrivate2_store, cvqcPrivate2_unary_reverse, two_mul, cvqcPrivate2_unary_append]
  rw [hStore] at hTransfer
  have hTail : cvqcPrivate2_Run (cfg .finishTail S)
      (cfg (.field false 0) (cvqcPrivate2_live [] (2 * w) (3 * w + 1) rev)) (w + 1) := by
    simpa [S, cvqcPrivate2_live, cvqcPrivate2_store, cvqcPrivate2_unary_length] using hTransfer
  exact thenRun hPop hTail

private def cvqcPrivate2_emitIntervalTail (w : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg (.field false 0) (cvqcPrivate2_live [] (2 * w) (3 * w + 1) rev))
      (cfg .finishTicket (cvqcPrivate2_live [] (2 * w + 1) (3 * w + 2)
        ((encodeWord (cvqcPrivate2_intervalTail w)).reverse ++ rev))) (8 * cvqcPrivate2_fieldBudget (3 * w + 2) + 2) := by
  let r := (encodeWord (cvqcPrivate2_intervalTail w)).reverse ++ rev
  have hFields := cvqcPrivate2_runFields false 0 (cvqcPrivate2_fields false) rfl [] (2 * w) (3 * w + 1) rev []
    (3 * w + 2) (by omega) (by omega)
  have hTail : compareBitGates (2 * w) (3 * w + 1) (3 * w + 1 + 1) false = cvqcPrivate2_intervalTail w := rfl
  rw [cvqcPrivate2_fields_render, hTail, show (cvqcPrivate2_fields false).length = 8 by decide] at hFields
  have hWidth : w + 1 + (2 * w + 1) = 3 * w + 2 := by omega
  have hStop := cvqcPrivate2_runPrefix [] (w + 1) (2 * w + 1) r (3 * w + 2) (by simp [hWidth])
  simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, hWidth, cvqcPrivate2_encodePrefix,
    comparePrefixGates, encodeWord, List.flatMap_nil, List.reverse_nil, List.nil_append] at hStop
  exact weaken (thenRun hFields hStop) (by omega)

/-- Serialize a complete interval from alternating lower and upper input bits. -/
def encodeInterleavedInterval (input : Str) : Str :=
  encodeInterval (splitThresholds input).1 (splitThresholds input).2

theorem encodeInterleavedInterval_spec (lower upper : Str) (h : lower.length = upper.length) :
    encodeInterleavedInterval (intervalInput lower upper) =
      encodeWord (intervalFlagGates lower.length lower upper) := by
  rw [encodeInterleavedInterval, splitThresholds_intervalInput _ _ h]
  exact encodeInterval_eq lower upper h.symm

private def cvqcPrivate2_intervalMachineRun (input : Str) :
    cvqcPrivate2_Run (cvqcPrivate2_initialInterval input) (cvqcPrivate2_final (encodeInterleavedInterval input))
      (400 * (input.length + 1) ^ 2) := by
  let lo := (splitThresholds input).1
  let hi := (splitThresholds input).2
  let w := lo.length
  have hWidth : hi.length = w := (cvqcPrivate2_splitThresholds_lengths input).1.symm
  have hInput : w ≤ input.length := (cvqcPrivate2_splitThresholds_lengths input).2
  let cap := 3 * w + 2
  let r₁ := (encodeComparator lo).reverse
  let r₂ := (cvqcPrivate2_encodePrefix (2 * w + 1) 0 hi).reverse ++ r₁
  let rev := (encodeInterleavedInterval input).reverse
  have hRead := cvqcPrivate2_readIntervalInput input
  have hFirst := cvqcPrivate2_runPrefix lo w 0 [] cap (by dsimp [cap, w]; omega) (false :: hi.reverse)
  have hFirst' : cvqcPrivate2_Run (cfg .prefix (cvqcPrivate2_live lo 0 w [] (false :: hi.reverse)))
      (cfg .finishTicket (cvqcPrivate2_live [] w (2 * w) r₁ (false :: hi.reverse)))
      (w * cvqcPrivate2_prefixBudget cap + 1) := by
    simpa [w, r₁, encodeComparator, two_mul] using hFirst
  have hLoad := cvqcPrivate2_loadUpperPrefix w hi r₁
  have hSecond := cvqcPrivate2_runPrefix hi (2 * w + 1) 0 r₁ cap
    (by simp only [Nat.add_zero, hWidth, cap]; omega) (true :: unary hi.length)
  have hPrevious : 2 * w + 1 + w = 3 * w + 1 := by omega
  have hSecond' : cvqcPrivate2_Run (cfg .prefix (cvqcPrivate2_live hi 0 (2 * w + 1) r₁ (true :: unary hi.length)))
      (cfg .finishTicket (cvqcPrivate2_live [] w (3 * w + 1) r₂ (true :: unary w))) (w * cvqcPrivate2_prefixBudget cap + 1) := by
    simpa only [Nat.add_zero, Nat.zero_add, r₂, hWidth, hPrevious] using hSecond
  have hSetup := cvqcPrivate2_setupIntervalTail w r₂
  have hTail := cvqcPrivate2_emitIntervalTail w r₂
  have hRev : (encodeWord (cvqcPrivate2_intervalTail w)).reverse ++ r₂ = rev := by
    simp [rev, encodeInterleavedInterval, encodeInterval, r₂, r₁, lo, hi, w,
      List.append_assoc]
  rw [hRev] at hTail
  have hFinish := cvqcPrivate2_runFinish (2 * w + 1) (3 * w + 2) rev
  have hRun := thenRun (thenRun (thenRun (thenRun (thenRun (thenRun hRead hFirst') hLoad)
    hSecond') hSetup) hTail) hFinish
  have hOut : rev.reverse = encodeInterleavedInterval input := List.reverse_reverse _
  rw [hOut] at hRun
  have hCode : (encodeInterleavedInterval input).length ≤ (8 * w + 3) * (9 * w + 10) :=
    encodeInterval_length lo hi hWidth
  apply weaken hRun
  calc
    _ ≤ 400 * (w + 1) ^ 2 := by
      change 2 * (w + 1) + (w * cvqcPrivate2_prefixBudget cap + 1) +
        (1 + (w + 1) + (hi.length + 1) + (hi.length + 1)) +
        (w * cvqcPrivate2_prefixBudget cap + 1) + (1 + (w + 1)) + (8 * cvqcPrivate2_fieldBudget (3 * w + 2) + 2) +
        (1 + ((2 * w + 1 + 1) + (3 * w + 2 + 1) + (rev.length + 1))) ≤ _
      simp only [cvqcPrivate2_prefixBudget, cvqcPrivate2_fieldBudget, cap, hWidth, rev, List.length_reverse]
      nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

/-- The finite-stack machine that emits both serialized comparators and their finish word. -/
def intervalMachine : FinTM2 where
  K := cvqcPrivate2_Stack
  Γ _ := Bool
  k₀ := .threshold
  k₁ := .output
  Λ := cvqcPrivate2_Label
  main := .readInterval
  σ := Option Bool
  initialState := none
  m := cvqcPrivate2_program

private theorem cvqcPrivate2_init_intervalMachine (input : Str) :
    initList intervalMachine input = cvqcPrivate2_initialInterval input := by
  change (⟨some cvqcPrivate2_Label.readInterval, none, (initList intervalMachine input).stk⟩ : cvqcPrivate2_Config) =
    ⟨some cvqcPrivate2_Label.readInterval, none, cvqcPrivate2_store input [] [] [] [] []⟩
  congr 1
  funext k
  cases k <;> rfl

/-- A direct polynomial-time witness for the full interleaved interval emitter. -/
noncomputable def intervalComputation :
    TM2ComputableInPolyTime (id : Str → Str) id encodeInterleavedInterval where
  tm := intervalMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 400 * (Polynomial.X + 1) ^ 2
  outputsFun input := by
    change cvqcPrivate2_Run (initList intervalMachine (input.map id))
      (haltList comparatorMachine ((encodeInterleavedInterval input).map id))
      ((400 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval input.length)
    simpa [id, cvqcPrivate2_init_intervalMachine, cvqcPrivate2_halt_machine] using cvqcPrivate2_intervalMachineRun input

theorem encodeInterleavedInterval_polytime : PolyTimeComputable encodeInterleavedInterval :=
  ⟨intervalComputation⟩

/-- Serialize one of the six interval tests directly from the binary root digits. -/
def encodeTicketInterval (rootDigits : Str) (i : Fin 6) : Str :=
  encodeInterval (DyadicTickets.lowerBitsFromRoot rootDigits i)
    (DyadicTickets.upperBitsFromRoot rootDigits i)

theorem encodeTicketInterval_eq (bits : ℕ) (hbits : 3 ≤ bits) (i : Fin 6) :
    let ds := thresholdBits (bits - 3) (DyadicTickets.powerInverseSqrtTwoFloor (bits - 3))
    encodeTicketInterval ds i =
      encodeWord (intervalFlagGates (bits + 1)
        (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)) := by
  let ds := thresholdBits (bits - 3) (DyadicTickets.powerInverseSqrtTwoFloor (bits - 3))
  obtain ⟨hLo, hUp⟩ := DyadicTickets.endpoints_eq_fromRoot bits hbits i
  change encodeInterval (DyadicTickets.lowerBitsFromRoot ds i)
      (DyadicTickets.upperBitsFromRoot ds i) = _
  rw [← hLo, ← hUp, encodeInterval_eq]
  · rw [DyadicTickets.lowerBits_length]
  · rw [DyadicTickets.lowerBits_length, DyadicTickets.upperBits_length]

end QSampVerif.ComparatorEmitter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealTicketMatrix


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate3_realTTicketMatrix_entry (i : Fin 6) (x y : Bool × Bool) :
    realTTicketMatrix i x y =
      realTicketBranchSign i true x.1 x.2 *
        (if y = (x.1, realTicketBranchBit i true x.2) then 1 else 0) := by
  fin_cases i
  · change (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) x y = (1 : ℝ) * (if y = (x.1, xor x.2 false) then 1 else 0)
    rw [Matrix.one_apply]
    simp only [Bool.xor_false, Prod.eta, one_mul]
    exact if_congr (eq_comm : x = y ↔ y = x) rfl rfl
  · change Matrix.diagonal (fun p : Bool × Bool => if p.1 then (-1 : ℝ) else 1) x y =
      (if x.1 then -1 else 1) * (if y = (x.1, xor x.2 false) then 1 else 0)
    simp only [Bool.xor_false, Prod.eta]
    by_cases h : x = y
    · subst y
      rw [Matrix.diagonal_apply_eq, if_pos rfl, mul_one]
    · rw [Matrix.diagonal_apply_ne _ h, if_neg (Ne.symm h), mul_zero]
  · change (if x.1 = y.1 ∧ x.2 ≠ y.2 then if y.2 then (-1 : ℝ) else 1 else 0) =
      (if !x.2 then -1 else 1) * (if y = (x.1, xor x.2 true) then 1 else 0)
    rcases x with ⟨a, b⟩
    rcases y with ⟨d, e⟩
    cases b <;> cases e <;> simp [eq_comm]
  · change (if x.1 = y.1 ∧ x.2 ≠ y.2 then if x.1 = y.2 then (-1 : ℝ) else 1 else 0) =
      (if xor x.1 x.2 then -1 else 1) * (if y = (x.1, xor x.2 true) then 1 else 0)
    rcases x with ⟨a, b⟩
    rcases y with ⟨d, e⟩
    cases a <;> cases b <;> cases e <;> simp [eq_comm]
  · change (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) x y = (1 : ℝ) * (if y = (x.1, xor x.2 false) then 1 else 0)
    rw [Matrix.one_apply]
    simp only [Bool.xor_false, Prod.eta, one_mul]
    exact if_congr (eq_comm : x = y ↔ y = x) rfl rfl
  · change (-(1 : Matrix (Bool × Bool) (Bool × Bool) ℝ)) x y = (-1 : ℝ) * (if y = (x.1, xor x.2 false) then 1 else 0)
    rw [Matrix.neg_apply, Matrix.one_apply]
    simp only [Bool.xor_false, Prod.eta]
    by_cases h : x = y
    · subst y
      simp
    · simp only [if_neg h, if_neg (Ne.symm h), neg_zero, mul_zero]

/-- An exact clean-workspace amplitude law gives the block-diagonal matrix of the selector
on the initialized workspace slice. -/
theorem realTicketSelector_submatrix_of_eval {b n : ℕ}
    (select : List (RealInstr n)) (basis : (Bool × Bool) × Qubits b → Qubits n)
    (hBasis : Function.Injective basis) (pick : Qubits b → Fin 6)
    (hAction : ∀ (ψ : Qubits n → ℝ) (x : Bool × Bool) (t : Qubits b),
      RealInstr.evalWord select ψ (basis (x, t)) =
        realTicketBranchSign (pick t) true x.1 x.2 *
          ψ (basis ((x.1, realTicketBranchBit (pick t) true x.2), t))) :
    (RealInstr.wordMatrix select).submatrix basis basis =
      Matrix.blockDiagonal (fun t => realTTicketMatrix (pick t)) := by
  ext ⟨x,t⟩ ⟨y,u⟩
  rw [Matrix.submatrix_apply]
  have hColumn : (RealInstr.wordMatrix select *ᵥ Pi.single (basis (y, u)) 1) (basis (x, t)) =
      RealInstr.wordMatrix select (basis (x, t)) (basis (y, u)) := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← hColumn, RealInstr.mulVec_wordMatrix, hAction, Matrix.blockDiagonal_apply]
  by_cases ht : t = u
  · subst u
    simp only [Pi.single_apply, hBasis.eq_iff, Prod.mk.injEq, and_true, if_true]
    simpa only [eq_comm] using (cvqcPrivate3_realTTicketMatrix_entry (pick t) x y).symm
  · have hDifferent : basis (y, u) ≠ basis ((x.1, realTicketBranchBit (pick t) true x.2), t) := by
      intro h
      exact ht (congrArg Prod.snd (hBasis h)).symm
    simp [ht, hDifferent]

section AmplificationError

open scoped Matrix.Norms.L2Operator

/-- The actual ambient prepare–select–unprepare word, amplified once, approximates the
realified T gate from a workspace initialized on the indicated spectator slice. -/
theorem norm_realTTicketPrepared_error {b n : ℕ} (hbits : 1 ≤ b) (wires : Fin b ↪ Fin n)
    (select : List (RealInstr n)) (k : Bool × Bool → TicketSpectators wires)
    (hk : Function.Injective k)
    (hAction :
      let basis := fun p : (Bool × Bool) × Qubits b => (ticketWireBasisEquiv wires).symm (k p.1, p.2)
      let pick := fun t : Qubits b => DyadicTickets.interval b hbits (ticketEquiv b t)
      ∀ (ψ : Qubits n → ℝ) (x : Bool × Bool) (t : Qubits b),
        RealInstr.evalWord select ψ (basis (x, t)) =
          realTicketBranchSign (pick t) true x.1 x.2 *
            ψ (basis ((x.1, realTicketBranchBit (pick t) true x.2), t)))
    (x : EuclideanSpace ℝ (Bool × Bool)) :
    let J := (ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)).submatrix id k
    let U := RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse)
    ‖Matrix.toEuclideanLin (obliviousAmplifier U Uᴴ (J * Jᴴ)) (Matrix.toEuclideanLin J x) -
      Matrix.toEuclideanLin J (Matrix.toEuclideanLin (realifyMatrix tMat) x)‖ ≤
        Real.sqrt (240 / (2 : ℝ) ^ b) * ‖x‖ := by
  let e := ticketWireBasisEquiv wires
  let basis (p : (Bool × Bool) × Qubits b) := e.symm (k p.1, p.2)
  let pick (t : Qubits b) := DyadicTickets.interval b hbits (ticketEquiv b t)
  let J := (ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)).submatrix id k
  let word := prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse
  let U := RealInstr.wordMatrix word
  have hBasis : Function.Injective basis := by
    intro p q h
    have hPair := e.symm.injective h
    have hTicket : p.2 = q.2 :=
      congrArg (fun z : TicketSpectators wires × Qubits b => z.2) hPair
    exact Prod.ext (hk (congrArg Prod.fst hPair)) hTicket
  have hSelect := realTicketSelector_submatrix_of_eval select basis hBasis pick hAction
  have hU : Uᴴ * U = 1 := by
    change (RealInstr.wordMatrix word)ᴴ * RealInstr.wordMatrix word = 1
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul word
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hJ : Jᴴ * J = 1 := ticketWireInclusion_zero_clean_isometry wires ⟨k, hk⟩
  have hSuccess : Jᴴ * U * J = ∑ t, (1 / (2 : ℝ) ^ b) • realTTicketMatrix (pick t) :=
    prepareSelectUnprepare_clean_block_average wires select k
      (fun t => realTTicketMatrix (pick t)) hSelect
  have hApprox : ‖Jᴴ * U * J - (1 / 2 : ℝ) • realifyMatrix tMat‖ ≤ 8 / (2 : ℝ) ^ b := by
    rw [hSuccess]
    exact norm_realTTicket_average_error b hbits
  have hConclusion := norm_obliviousAmplifier_initialized_sub_le U J (realifyMatrix tMat)
    hU hU' hJ realify_tMat_orthogonal _ (by positivity) hApprox x
  have hScalar : 30 * (8 / (2 : ℝ) ^ b) = 240 / (2 : ℝ) ^ b := by ring
  rw [hScalar] at hConclusion
  exact hConclusion

end AmplificationError


namespace RealCompilerLayout

/-- The six-way selector in the concrete comparator layout. -/
def tSelectWord (bits : ℕ) : List (RealInstr (width bits)) :=
  realTicketSelectorWord bits (comparator bits) (data bits) (phase bits) (zero bits) (spare bits)

/-- The unamplified T block encoding on the real compiler workspace. -/
def tBlockWord (bits : ℕ) : List (RealInstr (width bits)) :=
  prepareTicketWord (tickets bits) ++ tSelectWord bits ++ (prepareTicketWord (tickets bits)).reverse

/-- The physical H/CCZ word of one oblivious amplification step. -/
def amplifiedTWord (bits : ℕ) : List (RealInstr (width bits)) :=
  tBlockWord bits ++ reflectionWord bits ++ (tBlockWord bits).reverse ++
    reflectionWord bits ++ tBlockWord bits ++ minusWord bits

theorem amplifiedTWord_length (bits : ℕ) : (amplifiedTWord bits).length ≤ 9000 * (bits + 1) + 5000 := by
  have hS := realTicketSelectorWord_length bits (comparator bits) (data bits) (phase bits) (zero bits) (spare bits)
  change (tSelectWord bits).length ≤ _ at hS
  have hR := reflectionWord_length bits
  have hN := minusWord_length bits
  simp only [amplifiedTWord, tBlockWord, List.length_append, List.length_reverse,
    prepareTicketWord_length]
  omega

/-- Every CCZ in the amplified T implementation uses distinct wires. -/
theorem amplifiedTWord_distinct (bits : ℕ) :
    ∀ g ∈ amplifiedTWord bits, g.DistinctWires := by
  have hSelect : ∀ g ∈ tSelectWord bits, g.DistinctWires :=
    realTicketSelectorWord_distinct bits (comparator bits) (data bits) (phase bits)
      (zero bits) (spare bits) (comparator_ne_data bits) (comparator_ne_phase bits)
      (comparator_ne_zero bits) (comparator_ne_spare bits) (data_ne_spare bits)
      (phase_ne_spare bits) (zero_ne_spare bits)
  have hPrepare := prepareTicketWord_distinct (tickets bits)
  have hBlock : ∀ g ∈ tBlockWord bits, g.DistinctWires := by
    simp only [tBlockWord, List.forall_mem_append, List.mem_reverse, and_assoc]
    exact ⟨hPrepare, hSelect, hPrepare⟩
  simp only [amplifiedTWord, List.forall_mem_append, List.mem_reverse, and_assoc]
  exact ⟨hBlock, reflectionWord_distinct bits, hBlock, reflectionWord_distinct bits,
    hBlock, minusWord_distinct bits⟩

private theorem cvqcPrivate3_eval_tSelectWord (bits : ℕ) (hbits : 1 ≤ bits)
    (ψ : Qubits (width bits) → ℝ) (d : Bool × Bool) (t : Qubits bits) :
    let chosen := DyadicTickets.interval bits hbits (ticketEquiv bits t)
    RealInstr.evalWord (tSelectWord bits) ψ (basis bits d t) =
      realTicketBranchSign chosen true d.1 d.2 *
        ψ (basis bits (d.1, realTicketBranchBit chosen true d.2) t) := by
  have h := eval_realTicketSelectorWord bits hbits (comparator bits) (data bits)
    (phase bits) (zero bits) (spare bits) (comparator_ne_data bits) (comparator_ne_phase bits)
    (comparator_ne_zero bits) (comparator_ne_spare bits) (data_ne_phase bits) (phase_ne_zero bits)
    (data_ne_spare bits) (phase_ne_spare bits) (zero_ne_spare bits) ψ (basis bits d t)
    (basis_zero bits d t) (basis_clean_comparator bits d t)
  have hTicket : (fun i : Fin bits => ReversibleBitGate.restrictBasis (comparator bits) (basis bits d t) i.val) = t := by
    funext i
    exact basis_comparator_ticket bits d t i
  simpa only [tSelectWord, hTicket, ticketEquiv, Equiv.coe_fn_mk, basis_data, basis_phase,
    update_basis_phase] using h

private theorem cvqcPrivate3_compress_basis_submatrix {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix β β ℝ) (e : α → β) :
    let K := (1 : Matrix β β ℝ).submatrix id e
    Kᴴ * A * K = A.submatrix e e := by
  dsimp only
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  change (1 : Matrix β β ℝ).submatrix e (Equiv.refl β) *
      A.submatrix (Equiv.refl β) (Equiv.refl β) *
      (1 : Matrix β β ℝ).submatrix (Equiv.refl β) e = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one]

private theorem cvqcPrivate3_tSelectWord_clean_block (bits : ℕ) (hbits : 1 ≤ bits) :
    (cleanInclusion bits)ᴴ * RealInstr.wordMatrix (tSelectWord bits) * cleanInclusion bits =
      Matrix.blockDiagonal (fun t : Qubits bits => realTTicketMatrix
        (DyadicTickets.interval bits hbits (ticketEquiv bits t))) := by
  rw [cleanInclusion, cvqcPrivate3_compress_basis_submatrix]
  exact realTicketSelector_submatrix_of_eval (tSelectWord bits) (basisEmbedding bits)
    (basisEmbedding bits).injective _ (cvqcPrivate3_eval_tSelectWord bits hbits)

private theorem cvqcPrivate3_prepareTicketWord_clean_block (bits : ℕ) :
    (cleanInclusion bits)ᴴ * RealInstr.wordMatrix (prepareTicketWord (tickets bits)) * cleanInclusion bits =
      ticketRegisterMap (α := Bool × Bool) (RealInstr.wordMatrix (ticketHadamardWord bits)) := by
  rw [cleanInclusion, cvqcPrivate3_compress_basis_submatrix, prepareTicketWord_wordMatrix, Matrix.submatrix_submatrix]
  let e := ticketWireBasisEquiv (tickets bits)
  have hBasis (p : (Bool × Bool) × Qubits bits) :
      ticketWireBasisEquiv (tickets bits) (basisEmbedding bits p) = (spectators bits p.1, p.2) := by
    change e (basis bits p.1 p.2) = (spectators bits p.1, p.2)
    rw [basis_eq_ticketAssembly]
    exact e.apply_symm_apply _
  ext p q
  simp only [Matrix.submatrix_apply, Function.comp_apply, hBasis, ticketRegisterMap,
    localMatrixWithSpectators, Equiv.prodComm_apply, Prod.swap, Matrix.blockDiagonal_apply, (spectators bits).injective.eq_iff]

private theorem cvqcPrivate3_tBlockWord_intertwines (bits : ℕ) (hbits : 1 ≤ bits) :
    let H₀ := RealInstr.wordMatrix (ticketHadamardWord bits)
    let G : Qubits bits → Matrix (Bool × Bool) (Bool × Bool) ℝ := fun t =>
      realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))
    RealInstr.wordMatrix (tBlockWord bits) * cleanInclusion bits =
      cleanInclusion bits * ticketSelectEncoding H₀ G := by
  let K := cleanInclusion bits
  let H := RealInstr.wordMatrix (prepareTicketWord (tickets bits))
  let D := RealInstr.wordMatrix (tSelectWord bits)
  let H₀ := RealInstr.wordMatrix (ticketHadamardWord bits)
  let G (t : Qubits bits) := realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))
  let E := ticketRegisterMap (α := Bool × Bool) H₀
  let F := Matrix.blockDiagonal G
  have hK : Kᴴ * K = 1 := cleanInclusion_isometry bits
  have hH : Hᴴ * H = 1 := by
    dsimp only [H]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hH₀ : H₀ᴴ * H₀ = 1 := by
    dsimp only [H₀]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hE : Eᴴ * E = 1 := ticketRegisterMap_conjTranspose_mul_self H₀ hH₀
  have hD : Dᴴ * D = 1 := by
    dsimp only [D]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hF : Fᴴ * F = 1 := by
    have hG (t : Qubits bits) : (G t)ᴴ * G t = 1 := realTTicketMatrix_orthogonal _
    simp only [F, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hG]
    exact Matrix.blockDiagonal_one
  have hHE : H * K = K * E := mul_clean_embedding_of_compressed_isometry H K E hH hK hE
    (cvqcPrivate3_prepareTicketWord_clean_block bits)
  have hDF : D * K = K * F := mul_clean_embedding_of_compressed_isometry D K F hD hK hF
    (cvqcPrivate3_tSelectWord_clean_block bits hbits)
  have hHAdj : Hᴴ * K = K * Eᴴ := by
    calc
      _ = (Hᴴ * K) * (E * Eᴴ) := by rw [mul_eq_one_comm.mp hE, Matrix.mul_one]
      _ = (Hᴴ * (K * E)) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hHE, ← Matrix.mul_assoc Hᴴ H, hH, Matrix.one_mul]
  simp only [tBlockWord, RealInstr.wordMatrix_append, RealInstr.wordMatrix_reverse]
  change Hᴴ * (D * H) * K = K * (Eᴴ * F * E)
  rw [Matrix.mul_assoc, Matrix.mul_assoc D H K, hHE, ← Matrix.mul_assoc D K E, hDF]
  rw [Matrix.mul_assoc K F E, ← Matrix.mul_assoc Hᴴ K (F * E), hHAdj]
  simp only [Matrix.mul_assoc]

/-- The complete concrete H/CCZ word approximates realified T on initialized workspace. -/
theorem norm_amplifiedTWord_initialized_error (bits : ℕ) (hbits : 1 ≤ bits)
    (x : EuclideanSpace ℝ (Bool × Bool)) :
    ‖Matrix.toEuclideanLin (RealInstr.wordMatrix (amplifiedTWord bits)) (Matrix.toEuclideanLin (initialization bits) x) -
      Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) x)‖ ≤
      Real.sqrt (240 / (2 : ℝ) ^ bits) * ‖x‖ := by
  let J := initialization bits
  let K := cleanInclusion bits
  let J₀ := cleanTicketInitialization bits
  let U := RealInstr.wordMatrix (tBlockWord bits)
  let F := RealInstr.wordMatrix (reflectionWord bits)
  let N := RealInstr.wordMatrix (minusWord bits)
  let H₀ := RealInstr.wordMatrix (ticketHadamardWord bits)
  let G := fun t : Qubits bits => realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))
  let U₀ := ticketSelectEncoding H₀ G
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hH₀ : H₀ᴴ * H₀ = 1 := by
    dsimp only [H₀]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hU₀ : U₀ * U₀ᴴ = 1 :=
    mul_eq_one_comm.mp (ticketSelectEncoding_conjTranspose_mul_self H₀ G hH₀
      (fun t => realTTicketMatrix_orthogonal _))
  have hF : F * K = K * (1 - 2 * (J₀ * J₀ᴴ)) := by
    simpa only [two_mul, two_smul] using reflectionWord_mul_cleanInclusion bits
  have hN : N * K = -K := minusWord_mul_cleanInclusion bits
  have hAmp := obliviousAmplifier_eq_on_clean_embedding U Uᴴ F N K J₀ U₀ U₀ᴴ
    hU hU₀ (cleanInclusion_isometry bits) (cvqcPrivate3_tBlockWord_intertwines bits hbits) hF hN
  rw [cleanInclusion_mul_cleanTicketInitialization bits] at hAmp
  have hWord : RealInstr.wordMatrix (amplifiedTWord bits) * J =
      obliviousAmplifier U Uᴴ (J * Jᴴ) * J := by
    simp only [amplifiedTWord, RealInstr.wordMatrix_append, RealInstr.wordMatrix_reverse]
    simpa only [J, U, F, N, Matrix.mul_assoc] using hAmp
  have hAct : Matrix.toEuclideanLin (RealInstr.wordMatrix (amplifiedTWord bits)) (Matrix.toEuclideanLin J x) =
      Matrix.toEuclideanLin (obliviousAmplifier U Uᴴ (J * Jᴴ)) (Matrix.toEuclideanLin J x) := by
    apply WithLp.ofLp_injective 2
    change RealInstr.wordMatrix (amplifiedTWord bits) *ᵥ (J *ᵥ x.ofLp) =
      obliviousAmplifier U Uᴴ (J * Jᴴ) *ᵥ (J *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWord]
  rw [hAct]
  apply norm_realTTicketPrepared_error hbits (tickets bits) (tSelectWord bits) (spectators bits)
    (spectators bits).injective _ x
  dsimp only
  intro ψ d t
  simpa only [← basis_eq_ticketAssembly] using cvqcPrivate3_eval_tSelectWord bits hbits ψ d t

end RealCompilerLayout

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PhysicalEmitter


set_option autoImplicit false

namespace QSampVerif.PhysicalEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

/-- One tag bit, then one or three self-delimiting unary wire indices. -/
def encodeGate {n : ℕ} : RealInstr n → Str
  | .h i => false :: encNat i.val
  | .ccz i j k => true :: (encNat i.val ++ encNat j.val ++ encNat k.val)

/-- Encode a physical H/CCZ word in execution order. -/
def encodeWord {n : ℕ} (word : List (RealInstr n)) : Str := word.flatMap encodeGate

/-- Expose the wire indices and arity of a physical instruction for the common parser. -/
def wireFields {n : ℕ} : RealInstr n → ReversibleBitGate
  | .h i => .flip i.val
  | .ccz i j k => .toffoli i.val j.val k.val

theorem decodeGate_encodeGate_append {n : ℕ} (g : RealInstr n) (rest : Str) :
    ComparatorEmitter.decodeGate (encodeGate g ++ rest) = some (wireFields g, rest) := by
  have h : encodeGate g = ComparatorEmitter.encodeGate (wireFields g) := by cases g <;> rfl
  rw [h, ComparatorEmitter.decodeGate_encodeGate_append]

private inductive cvqcPrivate4_Field where
  | tag (bit : Bool)
  | wire (arg : Fin 5)

private def cvqcPrivate4_symbolic : Bool → List (RealInstr 5)
  | false => RealInstr.xWord 2 3 4
  | true => RealInstr.ccxWord 0 1 2

private def cvqcPrivate4_fields (mode : Bool) : List cvqcPrivate4_Field :=
  (cvqcPrivate4_symbolic mode).flatMap fun
    | .h i => [.tag false, .wire i]
    | .ccz i j k => [.tag true, .wire i, .wire j, .wire k]

private def cvqcPrivate4_Field.cvqcPrivate4_render (args : Fin 5 → ℕ) : cvqcPrivate4_Field → Str
  | .tag bit => [bit]
  | .wire i => encNat (args i)

private theorem cvqcPrivate4_fields_length (mode : Bool) : (cvqcPrivate4_fields mode).length ≤ 120 := by
  cases mode <;> decide

private def cvqcPrivate4_mode : ReversibleBitGate → Bool
  | .flip _ => false
  | .toffoli .. => true

private def cvqcPrivate4_operands (z a : ℕ) : ReversibleBitGate → Fin 5 → ℕ
  | .flip t => ![0, 0, t, z, a]
  | .toffoli i j t => ![i, j, t, z, a]

/-- Expand one reversible instruction into its canonical physical gate encoding. -/
def emitGate (z a : ℕ) (g : ReversibleBitGate) : Str :=
  (cvqcPrivate4_fields (cvqcPrivate4_mode g)).flatMap (cvqcPrivate4_Field.cvqcPrivate4_render (cvqcPrivate4_operands z a g))

/-- Replace each reversible instruction with its fixed H/CCZ template. -/
def emitWord (z a : ℕ) (word : List ReversibleBitGate) : Str :=
  word.flatMap (emitGate z a)

private theorem cvqcPrivate4_fields_substitute {n : ℕ} (w : Fin 5 → Fin n) (mode : Bool) :
    (cvqcPrivate4_fields mode).flatMap (cvqcPrivate4_Field.cvqcPrivate4_render fun i => (w i).val) =
      encodeWord ((cvqcPrivate4_symbolic mode).map fun
        | .h i => .h (w i)
        | .ccz i j k => .ccz (w i) (w j) (w k)) := by
  unfold cvqcPrivate4_fields encodeWord
  induction cvqcPrivate4_symbolic mode with
  | nil => rfl
  | cons g gs ih =>
    cases g <;>
      simp [cvqcPrivate4_Field.cvqcPrivate4_render, encodeGate, ih, List.append_assoc]

/-- The flip template is the existing exact clean-X gadget. -/
theorem emitGate_flip_eq {n : ℕ} (i z a : Fin n) :
    emitGate z.val a.val (.flip i.val) = encodeWord (RealInstr.xWord i z a) := by
  let w : Fin 5 → Fin n := ![i, i, i, z, a]
  calc
    _ = (cvqcPrivate4_fields false).flatMap (cvqcPrivate4_Field.cvqcPrivate4_render fun j => (w j).val) := rfl
    _ = encodeWord ((cvqcPrivate4_symbolic false).map fun
        | .h j => .h (w j)
        | .ccz j k l => .ccz (w j) (w k) (w l)) := cvqcPrivate4_fields_substitute w false
    _ = _ := rfl

/-- The Toffoli template is the existing Hadamard-CCZ-Hadamard gadget. -/
theorem emitGate_toffoli_eq {n : ℕ} (i j t z a : Fin n) :
    emitGate z.val a.val (.toffoli i.val j.val t.val) = encodeWord (RealInstr.ccxWord i j t) := by
  let w : Fin 5 → Fin n := ![i, j, t, z, a]
  calc
    _ = (cvqcPrivate4_fields true).flatMap (cvqcPrivate4_Field.cvqcPrivate4_render fun k => (w k).val) := rfl
    _ = encodeWord ((cvqcPrivate4_symbolic true).map fun
        | .h k => .h (w k)
        | .ccz k l m => .ccz (w k) (w l) (w m)) := cvqcPrivate4_fields_substitute w true
    _ = _ := rfl

/-- Encode the clean and borrowed wire indices followed by the reversible word. -/
def input (z a : ℕ) (word : List ReversibleBitGate) : Str :=
  encNat z ++ encNat a ++ ComparatorEmitter.encodeWord word

private abbrev cvqcPrivate4_Stack := Fin 5 ⊕ Fin 4
private def cvqcPrivate4_arg (i : Fin 5) : cvqcPrivate4_Stack := .inl i
private def cvqcPrivate4_source : cvqcPrivate4_Stack := .inr 0
private def cvqcPrivate4_scratch : cvqcPrivate4_Stack := .inr 1
private def cvqcPrivate4_reversed : cvqcPrivate4_Stack := .inr 2
private def cvqcPrivate4_output : cvqcPrivate4_Stack := .inr 3

private inductive cvqcPrivate4_Phase where
  | zero | spare | first | second | target | flip
  deriving DecidableEq

private instance cvqcPrivate4_instFintypePhase : Fintype cvqcPrivate4_Phase where
  elems := {.zero, .spare, .first, .second, .target, .flip}
  complete x := by cases x <;> decide

private inductive cvqcPrivate4_Label where
  | scan | read (phase : cvqcPrivate4_Phase)
  | emit (mode : Bool) (j : Fin 121)
  | copy (mode : Bool) (j : Fin 121) (i : Fin 5)
  | restore (mode : Bool) (j : Fin 121) (i : Fin 5)
  | clear (i : Fin 5) | finish
  deriving DecidableEq, Fintype

private def cvqcPrivate4_phaseArg : cvqcPrivate4_Phase → Fin 5
  | .zero => 3
  | .spare => 4
  | .first => 0
  | .second => 1
  | .target | .flip => 2

private def cvqcPrivate4_readNext : cvqcPrivate4_Phase → cvqcPrivate4_Label
  | .zero => .read .spare
  | .spare => .scan
  | .first => .read .second
  | .second => .read .target
  | .target => .emit true 0
  | .flip => .emit false 0

private def cvqcPrivate4_clearNext (i : Fin 5) : cvqcPrivate4_Label :=
  if i.val < 2 then .clear (i + 1)
  else if i.val = 2 then .scan
  else if i.val = 3 then .clear 4 else .finish

private def cvqcPrivate4_copyWrites : List (cvqcPrivate4_Stack × Bool) := [(cvqcPrivate4_scratch, true), (cvqcPrivate4_reversed, true)]

private def cvqcPrivate4_program : cvqcPrivate4_Label → Stmt cvqcPrivate4_Stack cvqcPrivate4_Label
  | .scan => onPop cvqcPrivate4_source
      (fun b => jump (.read (if b then .first else .flip))) (jump (.clear 3))
  | .read r => scanUnary cvqcPrivate4_source [(cvqcPrivate4_arg (cvqcPrivate4_phaseArg r), true)] (.read r) (jump (cvqcPrivate4_readNext r))
  | .emit b j =>
    match (cvqcPrivate4_fields b)[j.val]? with
    | none => jump (.clear 0)
    | some (.tag t) => write [(cvqcPrivate4_reversed, t)] (jump (.emit b (j + 1)))
    | some (.wire i) => jump (.copy b j i)
  | .copy b j i => sweep (cvqcPrivate4_arg i) (fun _ => cvqcPrivate4_copyWrites) (.copy b j i)
      (write [(cvqcPrivate4_reversed, false)] (jump (.restore b j i)))
  | .restore b j i => sweep cvqcPrivate4_scratch (fun bit => [(cvqcPrivate4_arg i, bit)]) (.restore b j i)
      (jump (.emit b (j + 1)))
  | .clear i => sweep (cvqcPrivate4_arg i) (fun _ => []) (.clear i) (jump (cvqcPrivate4_clearNext i))
  | .finish => sweep cvqcPrivate4_reversed (fun bit => [(cvqcPrivate4_output, bit)]) .finish .halt

private abbrev cvqcPrivate4_Config := Cfg cvqcPrivate4_Stack cvqcPrivate4_Label
private abbrev cvqcPrivate4_Run (a b : cvqcPrivate4_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate4_program) a (some b) t

private def cvqcPrivate4_store (args : Fin 5 → Str) (inp tmp rev out : Str) : Stacks cvqcPrivate4_Stack
  | .inl i => args i
  | .inr i => ![inp, tmp, rev, out] i

private def cvqcPrivate4_live (args : Fin 5 → ℕ) (inp rev : Str) : Stacks cvqcPrivate4_Stack :=
  cvqcPrivate4_store (fun i => List.replicate (args i) true) inp [] rev []

private def cvqcPrivate4_wireScratch (args : Fin 5 → ℕ) (inp rev : Str) (i : Fin 5) : Stacks cvqcPrivate4_Stack :=
  cvqcPrivate4_store (Function.update (fun j => List.replicate (args j) true) i [])
    inp (List.replicate (args i) true) rev []

private theorem cvqcPrivate4_store_update_arg (args : Fin 5 → Str) (inp tmp rev out : Str)
    (i : Fin 5) (value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev out) (cvqcPrivate4_arg i) value =
      cvqcPrivate4_store (Function.update args i value) inp tmp rev out := by
  funext k
  cases k with
  | inr j => rfl
  | inl j => simp [cvqcPrivate4_arg, cvqcPrivate4_store, Function.update_apply]

private theorem cvqcPrivate4_store_update_input (args : Fin 5 → Str) (inp tmp rev out value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev out) cvqcPrivate4_source value = cvqcPrivate4_store args value tmp rev out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem cvqcPrivate4_store_update_rev (args : Fin 5 → Str) (inp tmp rev out value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev out) cvqcPrivate4_reversed value = cvqcPrivate4_store args inp tmp value out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem cvqcPrivate4_store_update_scratch (args : Fin 5 → Str) (inp tmp rev out value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev out) cvqcPrivate4_scratch value = cvqcPrivate4_store args inp value rev out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem cvqcPrivate4_store_update_output (args : Fin 5 → Str) (inp tmp rev out value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev out) cvqcPrivate4_output value = cvqcPrivate4_store args inp tmp rev value := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private def cvqcPrivate4_runCopy (args : Fin 5 → ℕ) (inp rev : Str) (b : Bool) (j : Fin 121) (i : Fin 5) :
    cvqcPrivate4_Run (cfg (.copy b j i) (cvqcPrivate4_live args inp rev))
      (cfg (.restore b j i) (cvqcPrivate4_wireScratch args inp ((encNat (args i)).reverse ++ rev) i))
      (args i + 1) := by
  let S := cvqcPrivate4_live args inp rev
  let q := args i
  have hRun := sweepExecution cvqcPrivate4_program (cvqcPrivate4_arg i) (fun _ => cvqcPrivate4_copyWrites) (.copy b j i)
    (write [(cvqcPrivate4_reversed, false)] (jump (.restore b j i))) rfl (by
      intro bit k hk
      have he : k = (cvqcPrivate4_scratch, true) ∨ k = (cvqcPrivate4_reversed, true) := by simpa [cvqcPrivate4_copyWrites] using hk
      rcases he with rfl | rfl <;> simp [cvqcPrivate4_arg, cvqcPrivate4_scratch, cvqcPrivate4_reversed]) S
  have hCount : (S (cvqcPrivate4_arg i)).length = q := by simp [S, q, cvqcPrivate4_live, cvqcPrivate4_store, cvqcPrivate4_arg]
  have hWords : ((S (cvqcPrivate4_arg i)).flatMap fun _ => cvqcPrivate4_copyWrites) = (List.replicate q cvqcPrivate4_copyWrites).flatten := by
    simp [S, q, cvqcPrivate4_live, cvqcPrivate4_store, cvqcPrivate4_arg, List.flatMap_replicate]
  rw [hCount, hWords, stepAux_write, stepAux_jump] at hRun
  have hSt : deposit (List.replicate q cvqcPrivate4_copyWrites).flatten (Function.update S (cvqcPrivate4_arg i) []) =
      cvqcPrivate4_wireScratch args inp (List.replicate q true ++ rev) i := by
    funext k
    rw [deposit_replicate_apply]
    dsimp only [S, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_arg]
    cases k with
    | inl k => simp [cvqcPrivate4_wireScratch, cvqcPrivate4_copyWrites, cvqcPrivate4_store, cvqcPrivate4_scratch, cvqcPrivate4_reversed]
    | inr k =>
      fin_cases k <;> simp [cvqcPrivate4_wireScratch, cvqcPrivate4_copyWrites, cvqcPrivate4_store, cvqcPrivate4_scratch, cvqcPrivate4_reversed, q]
  rw [hSt] at hRun
  have hOut : deposit [(cvqcPrivate4_reversed, false)] (cvqcPrivate4_wireScratch args inp (List.replicate q true ++ rev) i) =
      cvqcPrivate4_wireScratch args inp ((encNat (args i)).reverse ++ rev) i := by
    change Function.update (cvqcPrivate4_wireScratch args inp (List.replicate q true ++ rev) i) cvqcPrivate4_reversed
      (false :: (List.replicate q true ++ rev)) = _
    unfold cvqcPrivate4_wireScratch
    rw [cvqcPrivate4_store_update_rev]
    simp [encNat, q, List.reverse_append, List.cons_append]
  rwa [hOut] at hRun

private def cvqcPrivate4_runRestore (args : Fin 5 → ℕ) (inp rev : Str) (b : Bool) (j : Fin 121) (i : Fin 5) :
    cvqcPrivate4_Run (cfg (.restore b j i) (cvqcPrivate4_wireScratch args inp rev i))
      (cfg (.emit b (j + 1)) (cvqcPrivate4_live args inp rev)) (args i + 1) := by
  let S := cvqcPrivate4_wireScratch args inp rev i
  have hRun := transferExecution cvqcPrivate4_program cvqcPrivate4_scratch (cvqcPrivate4_arg i) (.restore b j i) (jump (.emit b (j + 1)))
    rfl (by simp [cvqcPrivate4_arg, cvqcPrivate4_scratch]) S
  have hScratch : S cvqcPrivate4_scratch = List.replicate (args i) true := rfl
  have hArg : S (cvqcPrivate4_arg i) = [] := by
    change Function.update (fun j : Fin 5 => List.replicate (args j) true) i [] i = _
    rw [Function.update_self]
  have hSt : Function.update (Function.update S cvqcPrivate4_scratch []) (cvqcPrivate4_arg i)
      ((S cvqcPrivate4_scratch).reverse ++ S (cvqcPrivate4_arg i)) = cvqcPrivate4_live args inp rev := by
    rw [hScratch, hArg, List.reverse_replicate, List.append_nil]
    dsimp only [S, cvqcPrivate4_wireScratch, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_scratch, cvqcPrivate4_store_update_arg, Function.update_idem, Function.update_eq_self]
  rw [hSt, stepAux_jump] at hRun
  simpa only [hScratch, List.length_replicate] using hRun

private def cvqcPrivate4_fieldTime (cap : ℕ) : ℕ := 2 * cap + 3

private def cvqcPrivate4_runField (args : Fin 5 → ℕ) (inp rev : Str) (b : Bool) (j : Fin 121)
    (f : cvqcPrivate4_Field) (hf : (cvqcPrivate4_fields b)[j.val]? = some f) (cap : ℕ) (hCap : ∀ i, args i ≤ cap) :
    cvqcPrivate4_Run (cfg (.emit b j) (cvqcPrivate4_live args inp rev))
      (cfg (.emit b (j + 1)) (cvqcPrivate4_live args inp ((f.cvqcPrivate4_render args).reverse ++ rev))) (cvqcPrivate4_fieldTime cap) := by
  cases f with
  | tag t =>
    have h : cvqcPrivate4_Run (cfg (.emit b j) (cvqcPrivate4_live args inp rev))
        (cfg (.emit b (j + 1)) (cvqcPrivate4_live args inp (t :: rev))) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate4_program (.emit b j)) none _) = _
      rw [cvqcPrivate4_program, hf, stepAux_write, stepAux_jump]
      change some (cfg (cvqcPrivate4_Label.emit b (j + 1)) (Function.update (cvqcPrivate4_live args inp rev) cvqcPrivate4_reversed (t :: rev))) = _
      simp only [cvqcPrivate4_live, cvqcPrivate4_store_update_rev]
    exact weaken h (by unfold cvqcPrivate4_fieldTime; omega)
  | wire i =>
    have hEnter : cvqcPrivate4_Run (cfg (.emit b j) (cvqcPrivate4_live args inp rev))
        (cfg (.copy b j i) (cvqcPrivate4_live args inp rev)) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate4_program (.emit b j)) none _) = _
      rw [cvqcPrivate4_program, hf, stepAux_jump]
    have h := thenRun hEnter (thenRun (cvqcPrivate4_runCopy args inp rev b j i)
      (cvqcPrivate4_runRestore args inp ((encNat (args i)).reverse ++ rev) b j i))
    exact weaken h (by have := hCap i; unfold cvqcPrivate4_fieldTime; omega)

private theorem cvqcPrivate4_nextStage_val (j : Fin 121) (h : j.val < 120) : (j + 1).val = j.val + 1 := by
  change (j.val + 1) % 121 = j.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private def cvqcPrivate4_runFields (args : Fin 5 → ℕ) (inp rev : Str) (b : Bool) (j : Fin 121)
    (todo : List cvqcPrivate4_Field) (hTodo : (cvqcPrivate4_fields b).drop j.val = todo)
    (cap : ℕ) (hCap : ∀ i, args i ≤ cap) :
    cvqcPrivate4_Run (cfg (.emit b j) (cvqcPrivate4_live args inp rev))
      (cfg (.clear 0) (cvqcPrivate4_live args inp ((todo.flatMap (cvqcPrivate4_Field.cvqcPrivate4_render args)).reverse ++ rev)))
      (todo.length * cvqcPrivate4_fieldTime cap + 1) := by
  induction todo generalizing j rev with
  | nil =>
    have hField : (cvqcPrivate4_fields b)[j.val]? = none := by rw [← List.head?_drop, hTodo]; rfl
    simp only [List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil,
      Nat.zero_mul, Nat.zero_add]
    apply oneStep
    change some (stepAux (cvqcPrivate4_program (.emit b j)) none _) = _
    rw [cvqcPrivate4_program, hField, stepAux_jump]
  | cons f rest ih =>
    have hField : (cvqcPrivate4_fields b)[j.val]? = some f := by rw [← List.head?_drop, hTodo]; rfl
    have hLt : j.val < 120 :=
      (List.getElem?_eq_some_iff.mp hField).choose.trans_le (cvqcPrivate4_fields_length b)
    have hRest : (cvqcPrivate4_fields b).drop (j + 1).val = rest := by
      rw [cvqcPrivate4_nextStage_val j hLt, ← List.drop_drop, hTodo]
      rfl
    have hHead := cvqcPrivate4_runField args inp rev b j f hField cap hCap
    have hTail := ih ((f.cvqcPrivate4_render args).reverse ++ rev) (j + 1) hRest
    have hRun := thenRun hHead hTail
    simp only [List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact weaken hRun (by omega)

private def cvqcPrivate4_parseWire (phase : cvqcPrivate4_Phase) (args : Fin 5 → ℕ) (n : ℕ) (inp rev : Str)
    (hZero : args (cvqcPrivate4_phaseArg phase) = 0) :
    cvqcPrivate4_Run (cfg (.read phase) (cvqcPrivate4_live args (encNat n ++ inp) rev))
      (cfg (cvqcPrivate4_readNext phase) (cvqcPrivate4_live (Function.update args (cvqcPrivate4_phaseArg phase) n) inp rev)) (n + 1) := by
  let i := cvqcPrivate4_phaseArg phase
  let S := cvqcPrivate4_live args (encNat n ++ inp) rev
  have hRun := scanUnaryExecution cvqcPrivate4_program cvqcPrivate4_source [(cvqcPrivate4_arg i, true)] (.read phase)
    (jump (cvqcPrivate4_readNext phase)) rfl (by simp [cvqcPrivate4_arg, cvqcPrivate4_source]) S n inp (by
      change encNat n ++ inp = _
      simp [encNat, List.append_assoc])
  rw [stepAux_jump] at hRun
  have hStore : deposit (List.replicate n [(cvqcPrivate4_arg i, true)]).flatten (Function.update S cvqcPrivate4_source inp) =
      cvqcPrivate4_live (Function.update args i n) inp rev := by
    funext k
    rw [deposit_replicate_apply]
    dsimp only [S, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_input]
    cases k with
    | inr j => simp [cvqcPrivate4_arg, cvqcPrivate4_store]
    | inl j =>
      by_cases h : j = i
      · subst j
        simp [cvqcPrivate4_arg, cvqcPrivate4_store, show args i = 0 from hZero]
      · simp [cvqcPrivate4_arg, cvqcPrivate4_store, h, Ne.symm h]
  rwa [hStore] at hRun

private def cvqcPrivate4_clearWire (i : Fin 5) (args : Fin 5 → ℕ) (inp rev : Str) :
    cvqcPrivate4_Run (cfg (.clear i) (cvqcPrivate4_live args inp rev))
      (cfg (cvqcPrivate4_clearNext i) (cvqcPrivate4_live (Function.update args i 0) inp rev)) (args i + 1) := by
  let S := cvqcPrivate4_live args inp rev
  have hRun := discardExecution cvqcPrivate4_program (cvqcPrivate4_arg i) (.clear i) (jump (cvqcPrivate4_clearNext i)) rfl S
  rw [stepAux_jump] at hRun
  have hStore : Function.update S (cvqcPrivate4_arg i) [] = cvqcPrivate4_live (Function.update args i 0) inp rev := by
    dsimp only [S, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_arg]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  rw [hStore] at hRun
  have hLen : (S (cvqcPrivate4_arg i)).length = args i := by simp [S, cvqcPrivate4_live, cvqcPrivate4_store, cvqcPrivate4_arg]
  rwa [hLen] at hRun

private def cvqcPrivate4_argsBase (z a : ℕ) : Fin 5 → ℕ := ![0, 0, 0, z, a]

private def cvqcPrivate4_popTag (args : Fin 5 → ℕ) (tag : Bool) (inp rev : Str) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live args (tag :: inp) rev))
      (cfg (.read (if tag then .first else .flip)) (cvqcPrivate4_live args inp rev)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate4_program .scan) none _) = _
  rw [cvqcPrivate4_program, stepAux_onPop]
  change some (stepAux (jump (cvqcPrivate4_Label.read (if tag then cvqcPrivate4_Phase.first else cvqcPrivate4_Phase.flip))) (some tag)
    (Function.update (cvqcPrivate4_live args (tag :: inp) rev) cvqcPrivate4_source inp)) = _
  simp only [stepAux_jump, cvqcPrivate4_live, cvqcPrivate4_store_update_input]

private def cvqcPrivate4_parseGate (z a : ℕ) (g : ReversibleBitGate) (inp rev : Str) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live (cvqcPrivate4_argsBase z a) (ComparatorEmitter.encodeGate g ++ inp) rev))
      (cfg (.emit (cvqcPrivate4_mode g) 0) (cvqcPrivate4_live (cvqcPrivate4_operands z a g) inp rev)) (ComparatorEmitter.encodeGate g).length := by
  let A := cvqcPrivate4_argsBase z a
  cases g with
  | flip t =>
    have hStart := cvqcPrivate4_popTag A false (encNat t ++ inp) rev
    have hRead := cvqcPrivate4_parseWire .flip A t inp rev rfl
    have hArgs : Function.update A 2 t = cvqcPrivate4_operands z a (.flip t) := by
      funext j
      fin_cases j <;> rfl
    change cvqcPrivate4_Run _ (cfg (.emit false 0) (cvqcPrivate4_live (Function.update A 2 t) inp rev)) _ at hRead
    rw [hArgs] at hRead
    have hRun := thenRun hStart hRead
    simp only [ComparatorEmitter.encodeGate, List.cons_append, List.length_cons,
      encNat, List.length_append, List.length_replicate, cvqcPrivate4_mode]
    exact weaken hRun (by omega)
  | toffoli i j t =>
    let A₁ := Function.update A 0 i
    let A₂ := Function.update A₁ 1 j
    let A₃ := Function.update A₂ 2 t
    have hStart := cvqcPrivate4_popTag A true (encNat i ++ (encNat j ++ (encNat t ++ inp))) rev
    have hRead₁ := cvqcPrivate4_parseWire .first A i (encNat j ++ (encNat t ++ inp)) rev rfl
    have hRead₂ := cvqcPrivate4_parseWire .second A₁ j (encNat t ++ inp) rev rfl
    have hRead₃ := cvqcPrivate4_parseWire .target A₂ t inp rev rfl
    have hArgs : A₃ = cvqcPrivate4_operands z a (.toffoli i j t) := by
      funext k
      fin_cases k <;> rfl
    change cvqcPrivate4_Run _ (cfg (.emit true 0) (cvqcPrivate4_live A₃ inp rev)) _ at hRead₃
    rw [hArgs] at hRead₃
    have hRun := thenRun (thenRun (thenRun hStart hRead₁) hRead₂) hRead₃
    simp only [ComparatorEmitter.encodeGate, List.cons_append, List.append_assoc, cvqcPrivate4_mode]
    exact weaken hRun (by simp [encNat]; omega)

private theorem cvqcPrivate4_clearShape (args : Fin 5 → ℕ) :
    Function.update (Function.update (Function.update args 0 0) 1 0) 2 0 =
      cvqcPrivate4_argsBase (args 3) (args 4) := by
  funext i
  fin_cases i <;> rfl

private def cvqcPrivate4_clearOperands (args : Fin 5 → ℕ) (inp rev : Str) :
    cvqcPrivate4_Run (cfg (.clear 0) (cvqcPrivate4_live args inp rev)) (cfg .scan (cvqcPrivate4_live (cvqcPrivate4_argsBase (args 3) (args 4)) inp rev))
      ((args 0 + 1) + (args 1 + 1) + (args 2 + 1)) := by
  let A₁ := Function.update args 0 0
  let A₂ := Function.update A₁ 1 0
  let A₃ := Function.update A₂ 2 0
  have hFirst := cvqcPrivate4_clearWire 0 args inp rev
  have hSecond := cvqcPrivate4_clearWire 1 A₁ inp rev
  have hThird := cvqcPrivate4_clearWire 2 A₂ inp rev
  change cvqcPrivate4_Run (cfg (.clear 2) (cvqcPrivate4_live A₂ inp rev)) (cfg .scan (cvqcPrivate4_live A₃ inp rev)) (args 2 + 1) at hThird
  rw [show A₃ = cvqcPrivate4_argsBase (args 3) (args 4) from cvqcPrivate4_clearShape args] at hThird
  exact thenRun (thenRun hFirst hSecond) hThird

private theorem cvqcPrivate4_operands_ancillae (z a : ℕ) (g : ReversibleBitGate) :
    cvqcPrivate4_argsBase (cvqcPrivate4_operands z a g 3) (cvqcPrivate4_operands z a g 4) = cvqcPrivate4_argsBase z a := by cases g <;> rfl

private theorem cvqcPrivate4_parse_size_bound (z a : ℕ) (g : ReversibleBitGate) (cap : ℕ)
    (hCap : ∀ i, cvqcPrivate4_operands z a g i ≤ cap) :
    (ComparatorEmitter.encodeGate g).length ≤ 3 * cap + 4 := by
  have h₀ := hCap 0
  have h₁ := hCap 1
  have h₂ := hCap 2
  cases g with
  | flip t =>
    change t ≤ cap at h₂
    simp [ComparatorEmitter.encodeGate, encNat]
    omega
  | toffoli i j t =>
    change i ≤ cap at h₀
    change j ≤ cap at h₁
    change t ≤ cap at h₂
    simp [ComparatorEmitter.encodeGate, encNat]
    omega

private def cvqcPrivate4_gateTime (cap : ℕ) : ℕ := 400 * (cap + 1)

private def cvqcPrivate4_runGate (z a : ℕ) (g : ReversibleBitGate) (inp rev : Str) (cap : ℕ)
    (hCap : ∀ i, cvqcPrivate4_operands z a g i ≤ cap) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live (cvqcPrivate4_argsBase z a) (ComparatorEmitter.encodeGate g ++ inp) rev))
      (cfg .scan (cvqcPrivate4_live (cvqcPrivate4_argsBase z a) inp ((emitGate z a g).reverse ++ rev))) (cvqcPrivate4_gateTime cap) := by
  let A := cvqcPrivate4_operands z a g
  let out := (emitGate z a g).reverse ++ rev
  have hRead := cvqcPrivate4_parseGate z a g inp rev
  have hEmit := cvqcPrivate4_runFields A inp rev (cvqcPrivate4_mode g) 0 (cvqcPrivate4_fields (cvqcPrivate4_mode g)) rfl cap hCap
  change cvqcPrivate4_Run _ (cfg (.clear 0) (cvqcPrivate4_live A inp out)) _ at hEmit
  have hClear := cvqcPrivate4_clearOperands A inp out
  rw [show cvqcPrivate4_argsBase (A 3) (A 4) = cvqcPrivate4_argsBase z a from cvqcPrivate4_operands_ancillae z a g] at hClear
  have hSize := cvqcPrivate4_parse_size_bound z a g cap hCap
  have hFields := Nat.mul_le_mul_right (cvqcPrivate4_fieldTime cap) (cvqcPrivate4_fields_length (cvqcPrivate4_mode g))
  have h₀ := hCap 0
  have h₁ := hCap 1
  have h₂ := hCap 2
  apply weaken (thenRun (thenRun hRead hEmit) hClear)
  dsimp [A, cvqcPrivate4_gateTime, cvqcPrivate4_fieldTime] at *
  omega

private def cvqcPrivate4_runWord (z a : ℕ) (word : List ReversibleBitGate) (rev : Str) (cap : ℕ)
    (hCap : ∀ g ∈ word, ∀ i, cvqcPrivate4_operands z a g i ≤ cap) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live (cvqcPrivate4_argsBase z a) (ComparatorEmitter.encodeWord word) rev))
      (cfg .scan (cvqcPrivate4_live (cvqcPrivate4_argsBase z a) [] ((emitWord z a word).reverse ++ rev)))
      (word.length * cvqcPrivate4_gateTime cap) := by
  induction word generalizing rev with
  | nil =>
    simp only [ComparatorEmitter.encodeWord, emitWord, List.flatMap_nil, List.reverse_nil,
      List.nil_append, List.length_nil, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have hHead := cvqcPrivate4_runGate z a g (ComparatorEmitter.encodeWord gs) rev cap (hCap g (by simp))
    have hTail := ih ((emitGate z a g).reverse ++ rev)
      (fun g hg => hCap g (List.mem_cons_of_mem _ hg))
    have hRun := thenRun hHead hTail
    simp only [ComparatorEmitter.encodeWord, emitWord, List.flatMap_cons, List.reverse_append,
      List.append_assoc, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact weaken hRun (by omega)

private def cvqcPrivate4_initial (inp : Str) : cvqcPrivate4_Config := cfg (.read .zero) (cvqcPrivate4_live (fun _ => 0) inp [])

private def cvqcPrivate4_final (out : Str) : cvqcPrivate4_Config := ⟨none, none, cvqcPrivate4_store (fun _ => []) [] [] [] out⟩

private def cvqcPrivate4_readHeader (z a : ℕ) (tail : Str) :
    cvqcPrivate4_Run (cvqcPrivate4_initial (encNat z ++ encNat a ++ tail))
      (cfg .scan (cvqcPrivate4_live (cvqcPrivate4_argsBase z a) tail [])) ((z + 1) + (a + 1)) := by
  let A : Fin 5 → ℕ := fun _ => 0
  let B := Function.update A 3 z
  let C := Function.update B 4 a
  have hFirst := cvqcPrivate4_parseWire .zero A z (encNat a ++ tail) [] rfl
  have hSecond := cvqcPrivate4_parseWire .spare B a tail [] rfl
  have hState : C = cvqcPrivate4_argsBase z a := by funext j; fin_cases j <;> rfl
  change cvqcPrivate4_Run _ (cfg .scan (cvqcPrivate4_live C tail [])) _ at hSecond
  rw [hState] at hSecond
  simpa [cvqcPrivate4_initial, A, List.append_assoc] using thenRun hFirst hSecond

private def cvqcPrivate4_finishWord (z a : ℕ) (rev : Str) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live (cvqcPrivate4_argsBase z a) [] rev)) (cvqcPrivate4_final rev.reverse)
      (1 + (z + 1) + (a + 1) + (rev.length + 1)) := by
  let A := cvqcPrivate4_argsBase z a
  let B := Function.update A 3 0
  let C := Function.update B 4 0
  have hScan : cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live A [] rev)) (cfg (.clear 3) (cvqcPrivate4_live A [] rev)) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate4_program .scan) none _) = _
    rw [cvqcPrivate4_program, stepAux_onPop]
    rfl
  have hFirst := cvqcPrivate4_clearWire 3 A [] rev
  have hSecond := cvqcPrivate4_clearWire 4 B [] rev
  let S := cvqcPrivate4_live C [] rev
  have hTransfer := transferExecution cvqcPrivate4_program cvqcPrivate4_reversed cvqcPrivate4_output .finish .halt rfl
    (by decide) S
  have hArgs : (fun j => List.replicate (C j) true) = (fun _ : Fin 5 => ([] : Str)) := by
    funext j
    fin_cases j <;> rfl
  have hRev : S cvqcPrivate4_reversed = rev := rfl
  have hOut : S cvqcPrivate4_output = [] := rfl
  have hStore : Function.update (Function.update S cvqcPrivate4_reversed []) cvqcPrivate4_output
      ((S cvqcPrivate4_reversed).reverse ++ S cvqcPrivate4_output) = cvqcPrivate4_store (fun _ => []) [] [] [] rev.reverse := by
    rw [hRev, hOut, List.append_nil]
    dsimp only [S, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_rev, cvqcPrivate4_store_update_output, hArgs]
  rw [hStore, hRev] at hTransfer
  exact thenRun (thenRun (thenRun hScan hFirst) hSecond) hTransfer

private theorem cvqcPrivate4_word_size (word : List ReversibleBitGate) :
    word.length ≤ (ComparatorEmitter.encodeWord word).length := by
  induction word with
  | nil => simp [ComparatorEmitter.encodeWord]
  | cons g gs ih =>
    have hPos : 1 ≤ (ComparatorEmitter.encodeGate g).length := by
      cases g <;> simp [ComparatorEmitter.encodeGate]
    change gs.length + 1 ≤ (ComparatorEmitter.encodeGate g ++ ComparatorEmitter.encodeWord gs).length
    rw [List.length_append]
    omega

private theorem cvqcPrivate4_gate_size_le_word {word : List ReversibleBitGate} {g : ReversibleBitGate}
    (hg : g ∈ word) : (ComparatorEmitter.encodeGate g).length ≤
      (ComparatorEmitter.encodeWord word).length := by
  induction word with
  | nil => simp at hg
  | cons h hs ih =>
    change _ ≤ (ComparatorEmitter.encodeGate h ++ ComparatorEmitter.encodeWord hs).length
    rw [List.length_append]
    rcases List.mem_cons.mp hg with rfl | hg
    · omega
    · have := ih hg
      omega

private theorem cvqcPrivate4_operand_bounds (z a : ℕ) (word : List ReversibleBitGate)
    (g : ReversibleBitGate) (hg : g ∈ word) (i : Fin 5) :
    cvqcPrivate4_operands z a g i ≤ (input z a word).length := by
  have hCode := cvqcPrivate4_gate_size_le_word hg
  simp only [input, encNat, List.length_append, List.length_replicate, List.length_singleton]
  cases g <;> fin_cases i <;> simp [cvqcPrivate4_operands] <;>
    simp [ComparatorEmitter.encodeGate, encNat] at hCode <;> omega

private theorem cvqcPrivate4_rendered_size (fs : List cvqcPrivate4_Field) (args : Fin 5 → ℕ) (cap : ℕ)
    (hCap : ∀ i, args i ≤ cap) :
    (fs.flatMap (cvqcPrivate4_Field.cvqcPrivate4_render args)).length ≤ fs.length * (cap + 1) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hField : (f.cvqcPrivate4_render args).length ≤ cap + 1 := by
      cases f with
      | tag t => simp [cvqcPrivate4_Field.cvqcPrivate4_render]
      | wire i => simpa [cvqcPrivate4_Field.cvqcPrivate4_render, encNat] using hCap i
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem cvqcPrivate4_emitted_size (z a : ℕ) (word : List ReversibleBitGate) (cap : ℕ)
    (hCap : ∀ g ∈ word, ∀ i, cvqcPrivate4_operands z a g i ≤ cap) :
    (emitWord z a word).length ≤ word.length * (120 * (cap + 1)) := by
  induction word with
  | nil => simp [emitWord]
  | cons g gs ih =>
    have hGate := (cvqcPrivate4_rendered_size (cvqcPrivate4_fields (cvqcPrivate4_mode g)) (cvqcPrivate4_operands z a g) cap (hCap g (by simp))).trans
      (Nat.mul_le_mul_right (cap + 1) (cvqcPrivate4_fields_length (cvqcPrivate4_mode g)))
    have hTail := ih (fun k hk => hCap k (List.mem_cons_of_mem _ hk))
    change (emitGate z a g ++ emitWord z a gs).length ≤ (gs.length + 1) * (120 * (cap + 1))
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    change (emitGate z a g).length ≤ _ at hGate
    omega

private def cvqcPrivate4_machineRun (z a : ℕ) (word : List ReversibleBitGate) :
    cvqcPrivate4_Run (cvqcPrivate4_initial (input z a word)) (cvqcPrivate4_final (emitWord z a word))
      (600 * ((input z a word).length + 1) ^ 2) := by
  let cap := (input z a word).length
  let rev := (emitWord z a word).reverse
  have hCap := cvqcPrivate4_operand_bounds z a word
  have hHeader := cvqcPrivate4_readHeader z a (ComparatorEmitter.encodeWord word)
  have hWord := cvqcPrivate4_runWord z a word [] cap hCap
  have hFinish := cvqcPrivate4_finishWord z a rev
  rw [List.append_nil] at hWord
  have hRun := thenRun (thenRun hHeader hWord) hFinish
  have hOut : rev.reverse = emitWord z a word := List.reverse_reverse _
  rw [hOut] at hRun
  have hLen : z + a + 2 + (ComparatorEmitter.encodeWord word).length = cap := by
    simp [cap, input, encNat]
    omega
  have hCount : word.length ≤ cap := (cvqcPrivate4_word_size word).trans (by omega)
  have hSize := (cvqcPrivate4_emitted_size z a word cap hCap).trans
    (Nat.mul_le_mul_right (120 * (cap + 1)) hCount)
  have hSteps := Nat.mul_le_mul_right (cvqcPrivate4_gateTime cap) hCount
  apply weaken hRun
  change (z + 1 + (a + 1)) + word.length * cvqcPrivate4_gateTime cap +
    (1 + (z + 1) + (a + 1) + (rev.length + 1)) ≤ 600 * (cap + 1) ^ 2
  simp only [rev, List.length_reverse]
  unfold cvqcPrivate4_gateTime at *
  nlinarith

/-- The physical template emitter on its specified string format. -/
def physicalMachine : FinTM2 where
  K := cvqcPrivate4_Stack
  Γ _ := Bool
  k₀ := cvqcPrivate4_source
  k₁ := cvqcPrivate4_output
  Λ := cvqcPrivate4_Label
  main := .read .zero
  σ := Option Bool
  initialState := none
  m := cvqcPrivate4_program

private theorem cvqcPrivate4_init_physicalMachine (inp : Str) : initList physicalMachine inp = cvqcPrivate4_initial inp := by
  change (⟨some (cvqcPrivate4_Label.read .zero), none, (initList physicalMachine inp).stk⟩ : cvqcPrivate4_Config) =
    ⟨some (cvqcPrivate4_Label.read .zero), none, cvqcPrivate4_live (fun _ => 0) inp []⟩
  congr 1
  funext k
  cases k with
  | inl k => rfl
  | inr k => fin_cases k <;> rfl

private theorem cvqcPrivate4_halt_physicalMachine (out : Str) : haltList physicalMachine out = cvqcPrivate4_final out := by
  change (⟨none, none, (haltList physicalMachine out).stk⟩ : cvqcPrivate4_Config) =
    ⟨none, none, cvqcPrivate4_store (fun _ => []) [] [] [] out⟩
  congr 1
  funext k
  cases k with
  | inl k => rfl
  | inr k => fin_cases k <;> rfl

/-- On the specified input encoding, template replacement has a quadratic execution
with the output in execution order and all scratch stacks cleared. -/
noncomputable def physicalComputation :
    TM2ComputableInPolyTime
      (fun p : ℕ × ℕ × List ReversibleBitGate => input p.1 p.2.1 p.2.2)
      (id : Str → Str) (fun p => emitWord p.1 p.2.1 p.2.2) where
  tm := physicalMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 600 * (Polynomial.X + 1) ^ 2
  outputsFun p := by
    change cvqcPrivate4_Run (initList physicalMachine ((input p.1 p.2.1 p.2.2).map id))
      (haltList physicalMachine ((emitWord p.1 p.2.1 p.2.2).map id))
      ((600 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval (input p.1 p.2.1 p.2.2).length)
    simpa [id, cvqcPrivate4_init_physicalMachine, cvqcPrivate4_halt_physicalMachine] using
      cvqcPrivate4_machineRun p.1 p.2.1 p.2.2

private theorem cvqcPrivate4_runClockWitness {first last : cvqcPrivate4_Config} {cap : ℕ} (run : cvqcPrivate4_Run first last cap)
    (hFirst : first.l.isSome = true) (hLast : last.l = none) :
    ∃ t ≤ cap, (flip bind (TM2.step cvqcPrivate4_program))^[t + 1] (some first) = some last := by
  have hNonzero : run.steps ≠ 0 := by
    intro hZero
    have hSame : first = last := by
      have he := run.evals_in_steps
      rw [hZero] at he
      exact Option.some.inj he
    simp [hSame, hLast] at hFirst
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hNonzero
  have he := run.evals_in_steps
  rw [ht] at he
  exact ⟨t, by have := run.steps_le_m; omega, he⟩

/-- A total polynomial-time transducer agrees with the fixed physical templates on
lists of serialized reversible instructions, with unary clean and borrowed wires. -/
theorem emitWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (z a : ℕ) (word : List ReversibleBitGate), f (input z a word) = emitWord z a word := by
  let I := ℕ × ℕ × List ReversibleBitGate
  let inp : I → Str := fun p => input p.1 p.2.1 p.2.2
  let out : I → Str := fun p => emitWord p.1 p.2.1 p.2.2
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 600) ^ 3, ∃ cf : cvqcPrivate4_Config,
        (flip bind (TM2.step cvqcPrivate4_program))^[t + 1] (some (cvqcPrivate4_initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk cvqcPrivate4_output = out p := by
    let L := (inp p).length
    have hBound : 600 * (L + 1) ^ 2 ≤ (L + 600) ^ 3 := by
      rw [pow_succ' (L + 600) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hRun := weaken (cvqcPrivate4_machineRun p.1 p.2.1 p.2.2) hBound
    obtain ⟨t, ht, hEval⟩ := cvqcPrivate4_runClockWitness hRun rfl rfl
    exact ⟨t, ht, cvqcPrivate4_final (out p), hEval, rfl, rfl⟩
  obtain ⟨f, hF, hSpec⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate4_Stack) (Γ := fun _ => Bool) cvqcPrivate4_source cvqcPrivate4_output cvqcPrivate4_program (.read .zero) 600 3 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate4_Stack => ([] : Str)) cvqcPrivate4_source (inp p) =
          cvqcPrivate4_live (fun _ => 0) (inp p) [] := by
        funext k
        cases k with
        | inl k => rfl
        | inr k => fin_cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate4_initial, cfg, hInit] using hClock p)
  exact ⟨f, hF, fun z a w => hSpec (z, a, w)⟩

private theorem cvqcPrivate4_emitGate_place_eq {m n : ℕ} (hmn : m ≤ n) (z a : Fin n)
    (g : ReversibleBitGate) (h : ∀ i ∈ g.wires, i < m) :
    emitGate z.val a.val g = encodeWord (ReversibleBitGate.toRealWord (Fin.castLEEmb hmn) z a g) := by
  cases g with
  | flip t =>
    have ht := h t (by simp [ReversibleBitGate.wires])
    change _ = encodeWord (RealInstr.xWord
      (if h : t < m then Fin.castLEEmb hmn ⟨t, h⟩ else z) z a)
    rw [dif_pos ht]
    exact emitGate_flip_eq (Fin.castLEEmb hmn ⟨t, ht⟩) z a
  | toffoli i j t =>
    have hi := h i (by simp [ReversibleBitGate.wires])
    have hj := h j (by simp [ReversibleBitGate.wires])
    have ht := h t (by simp [ReversibleBitGate.wires])
    change _ = encodeWord (RealInstr.ccxWord
      (if h : i < m then Fin.castLEEmb hmn ⟨i, h⟩ else z)
      (if h : j < m then Fin.castLEEmb hmn ⟨j, h⟩ else z)
      (if h : t < m then Fin.castLEEmb hmn ⟨t, h⟩ else z))
    rw [dif_pos hi, dif_pos hj, dif_pos ht]
    exact emitGate_toffoli_eq (Fin.castLEEmb hmn ⟨i, hi⟩) (Fin.castLEEmb hmn ⟨j, hj⟩)
      (Fin.castLEEmb hmn ⟨t, ht⟩) z a

/-- The transducer emits the exact existing H/CCZ compilation on a prefix of the
physical register, as used by the comparator layout. -/
theorem emitWord_compileReal_eq {m n : ℕ} (hmn : m ≤ n) (z a : Fin n)
    (word : List ReversibleBitGate) (h : ∀ g ∈ word, ∀ i ∈ g.wires, i < m) :
    emitWord z.val a.val word =
      encodeWord (ReversibleBitGate.compileReal (Fin.castLEEmb hmn) z a word) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    have hg := cvqcPrivate4_emitGate_place_eq hmn z a g (h g List.mem_cons_self)
    have hTail := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simpa only [emitWord, encodeWord, ReversibleBitGate.compileReal, List.flatMap_cons,
      List.flatMap_append] using congrArg₂ (fun x y : Str => x ++ y) hg hTail

/-- The output of the interval emitter can be passed to physical template replacement
with just the two ancillary indices prepended. -/
theorem emitInterval_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lower upper : Str) (hWidth : lower.length = upper.length)
        {n : ℕ} (hPlacement : 3 * lower.length + 3 ≤ n) (z a : Fin n),
        f (encNat z.val ++ encNat a.val ++
          ComparatorEmitter.encodeInterleavedInterval (ComparatorEmitter.intervalInput lower upper)) =
          encodeWord (ReversibleBitGate.compileReal (Fin.castLEEmb hPlacement) z a
            (intervalFlagGates lower.length lower upper)) := by
  obtain ⟨f, hf, hRun⟩ := emitWord_polytime
  refine ⟨f, hf, fun lower upper hWidth n hPlacement z a => ?_⟩
  rw [ComparatorEmitter.encodeInterleavedInterval_spec lower upper hWidth]
  change f (input z.val a.val (intervalFlagGates lower.length lower upper)) = _
  rw [hRun, emitWord_compileReal_eq hPlacement]
  intro g hg i hi
  have hBound := intervalFlagGates_wires lower.length lower upper le_rfl hWidth.ge g hg i hi
  omega

end QSampVerif.PhysicalEmitter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GateWordReverse


set_option autoImplicit false

namespace QSampVerif.GateWordReverse

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive cvqcPrivate5_Stack where
  | input | gate | output
  deriving DecidableEq

private instance cvqcPrivate5_instFintypeStack : Fintype cvqcPrivate5_Stack where
  elems := {.input, .gate, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate5_Label where
  | tag | field (left : Fin 3) | emit
  deriving DecidableEq, Fintype

private def cvqcPrivate5_afterField (left : Fin 3) : cvqcPrivate5_Label :=
  if left.val = 0 then .emit else .field ⟨left.val - 1, by have := left.isLt; omega⟩

private def cvqcPrivate5_program : cvqcPrivate5_Label → Stmt cvqcPrivate5_Stack cvqcPrivate5_Label
  | .tag => onPop .input (fun b => write [(.gate, b)] (jump (.field (if b then 2 else 0)))) .halt
  | .field left => scanUnary .input [(.gate, true)] (.field left)
      (write [(.gate, false)] (jump (cvqcPrivate5_afterField left)))
  | .emit => sweep .gate (fun b => [(.output, b)]) .emit (jump .tag)

private abbrev cvqcPrivate5_Config := Cfg cvqcPrivate5_Stack cvqcPrivate5_Label
private abbrev cvqcPrivate5_Run (a b : cvqcPrivate5_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate5_program) a (some b) t

private def cvqcPrivate5_store (input gate out : Str) : Stacks cvqcPrivate5_Stack
  | .input => input
  | .gate => gate
  | .output => out

private def cvqcPrivate5_live (l : cvqcPrivate5_Label) (input gate out : Str) : cvqcPrivate5_Config := cfg l (cvqcPrivate5_store input gate out)

private def cvqcPrivate5_final (out : Str) : cvqcPrivate5_Config := ⟨none, none, cvqcPrivate5_store [] [] out⟩

private def cvqcPrivate5_tagRun (tag : Bool) (input out : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .tag (tag :: input) [] out) (cvqcPrivate5_live (.field (if tag then 2 else 0)) input [tag] out) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate5_program .tag) none (cvqcPrivate5_store (tag :: input) [] out)) = _
  rw [cvqcPrivate5_program, stepAux_onPop]
  change some (stepAux (write [(cvqcPrivate5_Stack.gate, tag)] (jump (cvqcPrivate5_Label.field (if tag then 2 else 0)))) (some tag)
    (Function.update (cvqcPrivate5_store (tag :: input) [] out) .input input)) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate5_fieldRun (left : Fin 3) (index : ℕ) (input gate out : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live (.field left) (encNat index ++ input) gate out)
      (cvqcPrivate5_live (cvqcPrivate5_afterField left) input ((encNat index).reverse ++ gate) out) (index + 1) := by
  let S := cvqcPrivate5_store (encNat index ++ input) gate out
  have h := scanUnaryExecution cvqcPrivate5_program cvqcPrivate5_Stack.input [(cvqcPrivate5_Stack.gate, true)] (.field left)
    (write [(cvqcPrivate5_Stack.gate, false)] (jump (cvqcPrivate5_afterField left))) rfl (by simp) S index input
    (by simp [S, cvqcPrivate5_store, encNat])
  rw [stepAux_write, stepAux_jump] at h
  have hStore : deposit (List.replicate index [(cvqcPrivate5_Stack.gate, true)]).flatten
      (Function.update S .input input) = cvqcPrivate5_store input (unary index ++ gate) out := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, cvqcPrivate5_store, unary]
  have hWrite : deposit [(cvqcPrivate5_Stack.gate, false)] (cvqcPrivate5_store input (unary index ++ gate) out) =
      cvqcPrivate5_store input ((encNat index).reverse ++ gate) out := by
    funext k
    cases k <;> simp [deposit, cvqcPrivate5_store, encNat, unary, List.reverse_append]
  rwa [hStore, hWrite] at h

private def cvqcPrivate5_emitRun (input gate out : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .emit input gate.reverse out) (cvqcPrivate5_live .tag input [] (gate ++ out)) (gate.length + 1) := by
  let S := cvqcPrivate5_store input gate.reverse out
  have h := transferExecution cvqcPrivate5_program cvqcPrivate5_Stack.gate .output .emit (jump .tag) rfl (by decide) S
  rw [stepAux_jump] at h
  have hStore : Function.update (Function.update S .gate []) cvqcPrivate5_Stack.output
      ((S .gate).reverse ++ S .output) = cvqcPrivate5_store input [] (gate ++ out) := by
    funext k
    cases k <;> simp [S, cvqcPrivate5_store]
  rw [hStore] at h
  simpa [S, cvqcPrivate5_store, cvqcPrivate5_live] using h

private def cvqcPrivate5_gateRun (g : ReversibleBitGate) (input out : Str) :
    let code := ComparatorEmitter.encodeGate g
    cvqcPrivate5_Run (cvqcPrivate5_live .tag (code ++ input) [] out) (cvqcPrivate5_live .tag input [] (code ++ out)) (3 * code.length) := by
  have h0 : cvqcPrivate5_afterField (0 : Fin 3) = .emit := by decide
  have h1 : cvqcPrivate5_afterField (1 : Fin 3) = .field 0 := by decide
  have h2 : cvqcPrivate5_afterField (2 : Fin 3) = .field 1 := by decide
  cases g with
  | flip t =>
    let code := ComparatorEmitter.encodeGate (.flip t)
    have hTag := cvqcPrivate5_tagRun false (encNat t ++ input) out
    have hField := cvqcPrivate5_fieldRun 0 t input [false] out
    rw [h0] at hField
    have hEmit := cvqcPrivate5_emitRun input code out
    have hCode : code.reverse = (encNat t).reverse ++ [false] := by
      simp [code, ComparatorEmitter.encodeGate, List.reverse_cons]
    rw [hCode] at hEmit
    have h := thenRun (thenRun hTag hField) hEmit
    have ht : 1 + (t + 1) + (code.length + 1) ≤ 3 * code.length := by
      simp [code, ComparatorEmitter.encodeGate, encNat]
      omega
    simpa [code, ComparatorEmitter.encodeGate, List.reverse_cons] using weaken h ht
  | toffoli a b t =>
    let code := ComparatorEmitter.encodeGate (.toffoli a b t)
    have hTag := cvqcPrivate5_tagRun true (encNat a ++ (encNat b ++ (encNat t ++ input))) out
    have hA := cvqcPrivate5_fieldRun 2 a (encNat b ++ (encNat t ++ input)) [true] out
    have hB := cvqcPrivate5_fieldRun 1 b (encNat t ++ input) ((encNat a).reverse ++ [true]) out
    have hT := cvqcPrivate5_fieldRun 0 t input ((encNat b).reverse ++ ((encNat a).reverse ++ [true])) out
    rw [h2] at hA
    rw [h1] at hB
    rw [h0] at hT
    have hEmit := cvqcPrivate5_emitRun input code out
    have hCode : code.reverse = (encNat t).reverse ++ ((encNat b).reverse ++ ((encNat a).reverse ++ [true])) := by
      simp [code, ComparatorEmitter.encodeGate, List.reverse_cons, List.reverse_append, List.append_assoc]
    rw [hCode] at hEmit
    have h := thenRun (thenRun (thenRun (thenRun hTag hA) hB) hT) hEmit
    have ht : 1 + (a + 1) + (b + 1) + (t + 1) + (code.length + 1) ≤ 3 * code.length := by
      simp [code, ComparatorEmitter.encodeGate, encNat]
      omega
    simpa only [code, ComparatorEmitter.encodeGate, List.cons_append, List.append_assoc] using weaken h ht

private def cvqcPrivate5_wordRun (word : List ReversibleBitGate) (out : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .tag (ComparatorEmitter.encodeWord word) [] out)
      (cvqcPrivate5_live .tag [] [] (ComparatorEmitter.encodeWord word.reverse ++ out))
      (3 * (ComparatorEmitter.encodeWord word).length) := by
  induction word generalizing out with
  | nil =>
    simpa [ComparatorEmitter.encodeWord] using EvalsToInTime.refl (TM2.step cvqcPrivate5_program) (cvqcPrivate5_live .tag [] [] out)
  | cons g gs ih =>
    have h := thenRun (cvqcPrivate5_gateRun g (ComparatorEmitter.encodeWord gs) out)
      (ih (ComparatorEmitter.encodeGate g ++ out))
    simpa only [ComparatorEmitter.encodeWord, List.flatMap_cons, List.reverse_cons,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_nil, List.nil_append, List.append_assoc,
      List.length_append, Nat.mul_add] using h

private def cvqcPrivate5_allRun (word : List ReversibleBitGate) :
    cvqcPrivate5_Run (cvqcPrivate5_live .tag (ComparatorEmitter.encodeWord word) [] []) (cvqcPrivate5_final (ComparatorEmitter.encodeWord word.reverse))
      (3 * (ComparatorEmitter.encodeWord word).length + 1) := by
  have hStop : cvqcPrivate5_Run (cvqcPrivate5_live .tag [] [] (ComparatorEmitter.encodeWord word.reverse))
      (cvqcPrivate5_final (ComparatorEmitter.encodeWord word.reverse)) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate5_program .tag) none _) = _
    rw [cvqcPrivate5_program, stepAux_onPop]
    rfl
  have h := cvqcPrivate5_wordRun word []
  rw [List.append_nil] at h
  exact thenRun h hStop

/-- Reverse the records of a serialized reversible circuit, preserving each gate's wire order. -/
theorem reverseReversible_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ word : List ReversibleBitGate,
      f (ComparatorEmitter.encodeWord word) = ComparatorEmitter.encodeWord word.reverse := by
  let inp := ComparatorEmitter.encodeWord
  let out := fun word : List ReversibleBitGate => ComparatorEmitter.encodeWord word.reverse
  have hClock (word : List ReversibleBitGate) :
      ∃ t ≤ ((inp word).length + 3) ^ 2, ∃ cf : cvqcPrivate5_Config,
        (flip bind (TM2.step cvqcPrivate5_program))^[t + 1] (some (cvqcPrivate5_live .tag (inp word) [] [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = out word := by
    let L := (inp word).length
    have hBound : 3 * L + 1 ≤ (L + 3) ^ 2 := by
      rw [pow_two]
      have h := Nat.mul_le_mul (show 3 ≤ L + 3 by omega) (show L + 1 ≤ L + 3 by omega)
      omega
    let h := weaken (cvqcPrivate5_allRun word) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp word).length + 3) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, cvqcPrivate5_final (out word), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate5_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate5_program .tag
    3 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro word
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate5_Stack => ([] : Str)) .input (inp word) = cvqcPrivate5_store (inp word) [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate5_live, cfg, hInit] using hClock word)
  exact ⟨f, hf, hs⟩

private theorem cvqcPrivate5_encodeShared {n : ℕ} (word : List (RealInstr n)) :
    PhysicalEmitter.encodeWord word = ComparatorEmitter.encodeWord (word.map PhysicalEmitter.wireFields) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    have hg : PhysicalEmitter.encodeGate g = ComparatorEmitter.encodeGate (PhysicalEmitter.wireFields g) := by
      cases g <;> rfl
    simp only [PhysicalEmitter.encodeWord, ComparatorEmitter.encodeWord, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [hg, ih]

/-- The same record format also reverses serialized physical H/CCZ words at every width. -/
theorem reverseReal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (word : List (RealInstr n)),
      f (PhysicalEmitter.encodeWord word) = PhysicalEmitter.encodeWord word.reverse := by
  obtain ⟨f, hf, hs⟩ := reverseReversible_polytime
  refine ⟨f, hf, fun n word => ?_⟩
  rw [cvqcPrivate5_encodeShared, hs, cvqcPrivate5_encodeShared, List.map_reverse]

end QSampVerif.GateWordReverse

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ThresholdInterleave


set_option autoImplicit false

namespace QSampVerif.ThresholdInterleave

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive cvqcPrivate6_Stack where
  | input | lowerReversed | lower | reversed | output
  deriving DecidableEq

private instance cvqcPrivate6_instFintypeStack : Fintype cvqcPrivate6_Stack where
  elems := {.input, .lowerReversed, .lower, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate6_Label where
  | readLower | restore | readUpper | finish
  deriving DecidableEq

private instance cvqcPrivate6_instFintypeLabel : Fintype cvqcPrivate6_Label where
  elems := {.readLower, .restore, .readUpper, .finish}
  complete k := by cases k <;> decide

private def cvqcPrivate6_program : cvqcPrivate6_Label → Stmt cvqcPrivate6_Stack cvqcPrivate6_Label
  | .readLower => onPop .input (fun tag => if tag then onPop .input
      (fun b => write [(.lowerReversed, b)] (jump .readLower)) .halt else jump .restore) .halt
  | .restore => sweep .lowerReversed (fun b => [(.lower, b)]) .restore (jump .readUpper)
  | .readUpper => onPop .input (fun tag => if tag then onPop .input
      (fun hi => onPop .lower (fun lo => write [(.reversed, lo), (.reversed, hi)] (jump .readUpper))
        (jump .finish)) (jump .finish) else jump .finish) (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate6_Config := Cfg cvqcPrivate6_Stack cvqcPrivate6_Label
private abbrev cvqcPrivate6_Run (a b : cvqcPrivate6_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate6_program) a (some b) t

private def cvqcPrivate6_store (inp lowRev low rev out : Str) : Stacks cvqcPrivate6_Stack
  | .input => inp
  | .lowerReversed => lowRev
  | .lower => low
  | .reversed => rev
  | .output => out

private theorem cvqcPrivate6_store_input (inp lowRev low rev out : Str) :
    cvqcPrivate6_store inp lowRev low rev out .input = inp := rfl

private theorem cvqcPrivate6_store_lower (inp lowRev low rev out : Str) :
    cvqcPrivate6_store inp lowRev low rev out .lower = low := rfl

private theorem cvqcPrivate6_input_update (inp lowRev low rev out tail : Str) :
    Function.update (cvqcPrivate6_store inp lowRev low rev out) .input tail = cvqcPrivate6_store tail lowRev low rev out := by
  funext k
  cases k <;> rfl

private theorem cvqcPrivate6_lower_update (inp lowRev low rev out tail : Str) :
    Function.update (cvqcPrivate6_store inp lowRev low rev out) .lower tail = cvqcPrivate6_store inp lowRev tail rev out := by
  funext k
  cases k <;> rfl

private def cvqcPrivate6_readLowState (inp rev : Str) : cvqcPrivate6_Config := cfg .readLower (cvqcPrivate6_store inp rev [] [] [])

private def cvqcPrivate6_readHighState (inp low rev : Str) : cvqcPrivate6_Config := cfg .readUpper (cvqcPrivate6_store inp [] low rev [])

private def cvqcPrivate6_final (out : Str) : cvqcPrivate6_Config := ⟨none, none, cvqcPrivate6_store [] [] [] [] out⟩

private def cvqcPrivate6_readLowRun (low tail rev : Str) :
    cvqcPrivate6_Run (cvqcPrivate6_readLowState (selfDelim low ++ tail) rev)
      (cfg .restore (cvqcPrivate6_store tail (low.reverse ++ rev) [] [] [])) (low.length + 1) := by
  induction low generalizing rev with
  | nil =>
    apply oneStep
    change some (stepAux (cvqcPrivate6_program .readLower) none (cvqcPrivate6_store (false :: tail) rev [] [] [])) = _
    rw [cvqcPrivate6_program, stepAux_onPop]
    simp only [cvqcPrivate6_store_input, Bool.false_eq_true, if_false, cvqcPrivate6_input_update, stepAux_jump,
      List.reverse_nil, List.nil_append]
  | cons b low ih =>
    have hStep : cvqcPrivate6_Run (cvqcPrivate6_readLowState (selfDelim (b :: low) ++ tail) rev)
        (cvqcPrivate6_readLowState (selfDelim low ++ tail) (b :: rev)) 1 := by
      let rest := selfDelim low ++ tail
      apply oneStep
      change some (stepAux (cvqcPrivate6_program .readLower) none (cvqcPrivate6_store (true :: b :: rest) rev [] [] [])) = _
      rw [cvqcPrivate6_program, stepAux_onPop]
      simp only [cvqcPrivate6_store_input, if_true, cvqcPrivate6_input_update]
      change some (stepAux (onPop cvqcPrivate6_Stack.input (fun b => write [(cvqcPrivate6_Stack.lowerReversed, b)] (jump cvqcPrivate6_Label.readLower))
        .halt) (some true) (cvqcPrivate6_store (b :: rest) rev [] [] [])) = _
      rw [stepAux_onPop]
      simp only [cvqcPrivate6_store_input, cvqcPrivate6_input_update]
      change some (stepAux (write [(cvqcPrivate6_Stack.lowerReversed, b)] (jump cvqcPrivate6_Label.readLower)) (some b)
        (cvqcPrivate6_store rest rev [] [] [])) = _
      rw [stepAux_write, stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    have h := thenRun hStep (ih (b :: rev))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1] using h

private def cvqcPrivate6_restoreRun (tail low : Str) :
    cvqcPrivate6_Run (cfg .restore (cvqcPrivate6_store tail low.reverse [] [] [])) (cvqcPrivate6_readHighState tail low []) (low.length + 1) := by
  let S := cvqcPrivate6_store tail low.reverse [] [] []
  have h := transferExecution cvqcPrivate6_program cvqcPrivate6_Stack.lowerReversed .lower .restore (jump .readUpper) rfl (by decide) S
  rw [stepAux_jump] at h
  have hStore : Function.update (Function.update S .lowerReversed []) cvqcPrivate6_Stack.lower
      ((S .lowerReversed).reverse ++ S .lower) = cvqcPrivate6_store tail [] low [] [] := by
    funext k
    cases k <;> simp [S, cvqcPrivate6_store]
  rw [hStore] at h
  simpa [S, cvqcPrivate6_store, cvqcPrivate6_readHighState] using h

private def cvqcPrivate6_readHighRun (low hi rev : Str) (hWidth : low.length = hi.length) :
    cvqcPrivate6_Run (cvqcPrivate6_readHighState (selfDelim hi) low rev)
      (cfg .finish (cvqcPrivate6_store [] [] [] ((ComparatorEmitter.intervalInput low hi).reverse ++ rev) []))
      (hi.length + 1) := by
  induction hi generalizing low rev with
  | nil =>
    have hLow : low = [] := by simpa using hWidth
    subst low
    apply oneStep
    change some (stepAux (cvqcPrivate6_program .readUpper) none (cvqcPrivate6_store [false] [] [] rev [])) = _
    rw [cvqcPrivate6_program, stepAux_onPop]
    simp only [cvqcPrivate6_store_input, Bool.false_eq_true, if_false, cvqcPrivate6_input_update, stepAux_jump,
      ComparatorEmitter.intervalInput, List.reverse_nil, List.nil_append]
  | cons b hi ih =>
    cases low with
    | nil => simp at hWidth
    | cons a low =>
      have hWidth' : low.length = hi.length := by simpa using hWidth
      have hStep : cvqcPrivate6_Run (cvqcPrivate6_readHighState (selfDelim (b :: hi)) (a :: low) rev)
          (cvqcPrivate6_readHighState (selfDelim hi) low (b :: a :: rev)) 1 := by
        let rest := selfDelim hi
        apply oneStep
        change some (stepAux (cvqcPrivate6_program .readUpper) none (cvqcPrivate6_store (true :: b :: rest) [] (a :: low) rev [])) = _
        rw [cvqcPrivate6_program, stepAux_onPop]
        simp only [cvqcPrivate6_store_input, if_true, cvqcPrivate6_input_update]
        change some (stepAux (onPop cvqcPrivate6_Stack.input (fun bit => onPop cvqcPrivate6_Stack.lower
          (fun lo => write [(cvqcPrivate6_Stack.reversed, lo), (cvqcPrivate6_Stack.reversed, bit)] (jump cvqcPrivate6_Label.readUpper))
            (jump cvqcPrivate6_Label.finish)) (jump cvqcPrivate6_Label.finish)) (some true) (cvqcPrivate6_store (b :: rest) [] (a :: low) rev [])) = _
        rw [stepAux_onPop]
        simp only [cvqcPrivate6_store_input, cvqcPrivate6_input_update]
        change some (stepAux (onPop cvqcPrivate6_Stack.lower
          (fun lo => write [(cvqcPrivate6_Stack.reversed, lo), (cvqcPrivate6_Stack.reversed, b)] (jump cvqcPrivate6_Label.readUpper))
            (jump cvqcPrivate6_Label.finish)) (some b) (cvqcPrivate6_store rest [] (a :: low) rev [])) = _
        rw [stepAux_onPop]
        simp only [cvqcPrivate6_store_lower, cvqcPrivate6_lower_update]
        change some (stepAux (write [(cvqcPrivate6_Stack.reversed, a), (cvqcPrivate6_Stack.reversed, b)] (jump cvqcPrivate6_Label.readUpper))
          (some a) (cvqcPrivate6_store rest [] low rev [])) = _
        rw [stepAux_write, stepAux_jump]
        congr 2
        funext k
        cases k <;> rfl
      have h := thenRun hStep (ih low (b :: a :: rev) hWidth')
      simpa only [ComparatorEmitter.intervalInput, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append, List.length_cons, Nat.add_comm 1] using h

private def cvqcPrivate6_finishRun (out : Str) :
    cvqcPrivate6_Run (cfg .finish (cvqcPrivate6_store [] [] [] out.reverse [])) (cvqcPrivate6_final out) (out.length + 1) := by
  let S := cvqcPrivate6_store [] [] [] out.reverse []
  have h := transferExecution cvqcPrivate6_program cvqcPrivate6_Stack.reversed .output .finish .halt rfl (by decide) S
  have hStore : Function.update (Function.update S .reversed []) cvqcPrivate6_Stack.output
      ((S .reversed).reverse ++ S .output) = cvqcPrivate6_store [] [] [] [] out := by
    funext k
    cases k <;> simp [S, cvqcPrivate6_store]
  rw [hStore] at h
  simpa [S, cvqcPrivate6_store, cvqcPrivate6_final] using h

private theorem cvqcPrivate6_interleave_length (lo hi : Str) : (ComparatorEmitter.intervalInput lo hi).length ≤ lo.length + hi.length := by
  induction lo generalizing hi with
  | nil => cases hi <;> simp [ComparatorEmitter.intervalInput]
  | cons a lo ih =>
    cases hi with
    | nil => simp [ComparatorEmitter.intervalInput]
    | cons b hi =>
      have h := ih hi
      simp [ComparatorEmitter.intervalInput]
      omega

private theorem cvqcPrivate6_selfDelim_length (w : Str) : (selfDelim w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [selfDelim, List.flatMap_cons] at ih ⊢; omega

private def cvqcPrivate6_allRun (lo hi : Str) (hWidth : lo.length = hi.length) :
    cvqcPrivate6_Run (cvqcPrivate6_readLowState (tup [lo, hi]) []) (cvqcPrivate6_final (ComparatorEmitter.intervalInput lo hi))
      (6 * ((tup [lo, hi]).length + 1)) := by
  let out := ComparatorEmitter.intervalInput lo hi
  have hLow := cvqcPrivate6_readLowRun lo (selfDelim hi) []
  have hHigh := cvqcPrivate6_readHighRun lo hi [] hWidth
  rw [List.append_nil] at hLow hHigh
  have h := thenRun (thenRun (thenRun hLow (cvqcPrivate6_restoreRun (selfDelim hi) lo)) hHigh) (cvqcPrivate6_finishRun out)
  have hInput : tup [lo, hi] = selfDelim lo ++ selfDelim hi := by simp [tup]
  rw [hInput]
  apply weaken h
  have hSize := cvqcPrivate6_interleave_length lo hi
  change lo.length + 1 + (lo.length + 1) + (hi.length + 1) + (out.length + 1) ≤ _
  dsimp only [out]
  simp [cvqcPrivate6_selfDelim_length]
  omega

/-- Read a framed pair of equal-width strings and emit alternating bits, in order. -/
theorem interleave_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lo hi : Str, lo.length = hi.length → f (tup [lo, hi]) = ComparatorEmitter.intervalInput lo hi := by
  let I := {p : Str × Str // p.1.length = p.2.length}
  let inp (p : I) := tup [p.val.1, p.val.2]
  let out (p : I) := ComparatorEmitter.intervalInput p.val.1 p.val.2
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 6) ^ 2, ∃ cf : cvqcPrivate6_Config,
        (flip bind (TM2.step cvqcPrivate6_program))^[t + 1] (some (cvqcPrivate6_readLowState (inp p) [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 6 * (L + 1) ≤ (L + 6) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (cvqcPrivate6_allRun p.val.1 p.val.2 p.property) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp p).length + 6) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, cvqcPrivate6_final (out p), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate6_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate6_program .readLower
    6 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate6_Stack => ([] : Str)) .input (inp p) =
          cvqcPrivate6_store (inp p) [] [] [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate6_readLowState, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun lo hi h => hs ⟨(lo, hi), h⟩⟩

namespace UnaryOffset

private def cvqcPrivate6_dropProgram : Bool → Stmt Bool Bool
  | false => onPop false (fun _ => onPop false (fun _ => onPop false (fun _ => jump true) .halt) .halt) .halt
  | true => sweep false (fun bit => [(true, bit)]) true .halt

private def cvqcPrivate6_store (n out : ℕ) : Stacks Bool
  | false => unary n
  | true => unary out

private abbrev cvqcPrivate6_Config := Cfg Bool Bool
private abbrev cvqcPrivate6_Run (a b : cvqcPrivate6_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate6_dropProgram) a (some b) t

private def cvqcPrivate6_final (n : ℕ) : cvqcPrivate6_Config := ⟨none, none, cvqcPrivate6_store 0 n⟩

private def cvqcPrivate6_dropRun (n : ℕ) : cvqcPrivate6_Run (cfg false (cvqcPrivate6_store (n + 3) 0)) (cvqcPrivate6_final n) (n + 2) := by
  have hStart : cvqcPrivate6_Run (cfg false (cvqcPrivate6_store (n + 3) 0)) (cfg true (cvqcPrivate6_store n 0)) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate6_dropProgram false) none _) = _
    simp [cvqcPrivate6_dropProgram, stepAux_onPop, cvqcPrivate6_store, unary, List.replicate_succ, stepAux_jump, cfg]
    funext k
    cases k <;> rfl
  have h := transferExecution cvqcPrivate6_dropProgram false true true .halt rfl (by decide) (cvqcPrivate6_store n 0)
  have hStore : Function.update (Function.update (cvqcPrivate6_store n 0) false []) true
      (((cvqcPrivate6_store n 0) false).reverse ++ (cvqcPrivate6_store n 0) true) = cvqcPrivate6_store 0 n := by
    funext k
    cases k <;> simp [cvqcPrivate6_store, unary]
  rw [hStore] at h
  have hTime : ((cvqcPrivate6_store n 0) false).length + 1 = n + 1 := by simp [cvqcPrivate6_store, unary]
  rw [hTime] at h
  have hAll := thenRun hStart h
  have hClock : 1 + (n + 1) = n + 2 := by omega
  rwa [hClock] at hAll

private theorem cvqcPrivate6_dropThree_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n : ℕ, f (unary (n + 3)) = unary n := by
  let inp (n : ℕ) := unary (n + 3)
  let out := unary
  have hClock (n : ℕ) :
      ∃ t ≤ ((inp n).length + 1) ^ 1, ∃ cf : cvqcPrivate6_Config,
        (flip bind (TM2.step cvqcPrivate6_dropProgram))^[t + 1] (some (cfg false (cvqcPrivate6_store (n + 3) 0))) = some cf ∧
          cf.l = none ∧ cf.stk true = out n := by
    let h := cvqcPrivate6_dropRun n
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ n + 2 := h.steps_le_m
    have hLen : (inp n).length = n + 3 := by simp [inp, unary]
    exact ⟨t, by rw [pow_one, hLen]; omega, cvqcPrivate6_final n, he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Bool) (Γ := fun _ => Bool) false true cvqcPrivate6_dropProgram false
    1 1 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro n
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Bool => ([] : Str)) false (inp n) = cvqcPrivate6_store (n + 3) 0 := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock n)
  exact ⟨f, hf, hs⟩

end UnaryOffset

private theorem cvqcPrivate6_zerosFlat (w : Str) : w.flatMap (fun _ => [false]) = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih, List.replicate_succ]

private theorem cvqcPrivate6_frameBits_polytime (header trailer : Str) :
    PolyTimeComputable (fun w => header ++ w ++ trailer) := by
  have h : StringTransducers.rewriteBits header trailer (fun b => [b]) =
      (fun w => header ++ w ++ trailer) := by funext w; simp [StringTransducers.rewriteBits]
  rw [← h]
  exact StringTransducers.rewriteBits_polytime _ _ _

private theorem cvqcPrivate6_frameZeros_polytime (header trailer : Str) :
    PolyTimeComputable (fun w : Str => header ++ List.replicate w.length false ++ trailer) := by
  have h : StringTransducers.rewriteBits header trailer (fun _ => [false]) =
      (fun w => header ++ List.replicate w.length false ++ trailer) := by
    funext w
    unfold StringTransducers.rewriteBits
    rw [cvqcPrivate6_zerosFlat]
  rw [← h]
  exact StringTransducers.rewriteBits_polytime _ _ _

private theorem cvqcPrivate6_upperCodes (i : Fin 6) : PolyTimeComputable (fun ds => DyadicTickets.upperBitsFromRoot ds i) := by
  fin_cases i
  · exact cvqcPrivate6_frameBits_polytime [false] [true, false, false]
  · exact cvqcPrivate6_frameZeros_polytime [false, false] [true, false]
  · exact cvqcPrivate6_frameBits_polytime [false] [false, true, false]
  · exact cvqcPrivate6_frameBits_polytime [false, false] [true, false]
  · exact cvqcPrivate6_frameBits_polytime [false] [true, true, false]
  · exact cvqcPrivate6_frameZeros_polytime [false, false, false] [true]

private theorem cvqcPrivate6_lowerCodes (i : Fin 6) : PolyTimeComputable (fun ds => DyadicTickets.lowerBitsFromRoot ds i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [DyadicTickets.lowerBitsFromRoot, Fin.cases_zero, List.replicate_add, List.nil_append] using
      cvqcPrivate6_frameZeros_polytime [] (List.replicate 4 false)
  · exact cvqcPrivate6_upperCodes j.castSucc

/-- Serialize each reversible comparator directly from unary ticket precision. The
machine uses exactly the binary root digits proved sufficient for the dyadic endpoints. -/
theorem comparatorFromPrecision_polytime (i : Fin 6) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
      f (unary bits) = ComparatorEmitter.encodeWord (intervalFlagGates (bits + 1)
        (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)) := by
  obtain ⟨drop, hDrop, hd⟩ := UnaryOffset.cvqcPrivate6_dropThree_polytime
  obtain ⟨zip, hZip, hz⟩ := interleave_polytime
  let root (w : Str) := thresholdBits w.length (DyadicTickets.powerInverseSqrtTwoFloor w.length)
  let pair (ds : Str) := tup [DyadicTickets.lowerBitsFromRoot ds i, DyadicTickets.upperBitsFromRoot ds i]
  let compose := ComparatorEmitter.encodeInterleavedInterval ∘ (zip ∘ (pair ∘ (root ∘ drop)))
  have hRoot : PolyTimeComputable root := DyadicTickets.binaryRoot_polytime
  have hPair : PolyTimeComputable pair := (cvqcPrivate6_lowerCodes i).tup2 (cvqcPrivate6_upperCodes i)
  refine ⟨compose, ComparatorEmitter.encodeInterleavedInterval_polytime.comp
    (hZip.comp (hPair.comp (hRoot.comp hDrop))), fun bits hBits => ?_⟩
  let p := bits - 3
  let ds := thresholdBits p (DyadicTickets.powerInverseSqrtTwoFloor p)
  have hBs : bits = p + 3 := (Nat.sub_add_cancel hBits).symm
  have hDropSpec : drop (unary bits) = unary p := by rw [hBs, hd]
  have hRootSpec : root (drop (unary bits)) = ds := by
    rw [hDropSpec]
    simp [root, unary, ds]
  have hLen : (DyadicTickets.lowerBitsFromRoot ds i).length = (DyadicTickets.upperBitsFromRoot ds i).length := by
    rw [DyadicTickets.lowerBitsFromRoot_length, DyadicTickets.upperBitsFromRoot_length]
  obtain ⟨hLower, hUpper⟩ := DyadicTickets.endpoints_eq_fromRoot bits hBits i
  change ComparatorEmitter.encodeInterleavedInterval
    (zip (pair (root (drop (unary bits))))) = _
  rw [hRootSpec]
  unfold pair
  rw [hz _ _ hLen, ComparatorEmitter.encodeInterleavedInterval_spec _ _ hLen, ← hLower, ← hUpper,
    DyadicTickets.lowerBits_length]

end QSampVerif.ThresholdInterleave

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TicketWordAssembly


set_option autoImplicit false

namespace QSampVerif.TicketWordAssembly

open QAlgorithms.Complexity RealCompilerLayout

private theorem cvqcPrivate7_copies_eq_length (k : ℕ) (w : Str) :
    w.flatMap (fun _ => unary k) = unary (k * w.length) := by
  induction w with
  | nil => simp [unary]
  | cons b w ih =>
    simp only [List.flatMap_cons, List.length_cons, ih, Nat.mul_succ]
    rw [Nat.add_comm (k * w.length)]
    exact (List.replicate_add k (k * w.length) true).symm

/-- An affine unary output field can be computed directly without storing a binary integer. -/
def affineField (a b : ℕ) : Str → Str := StringTransducers.rewriteBits (unary b) [false] (fun _ => unary a)

theorem affineField_polytime (a b : ℕ) : PolyTimeComputable (affineField a b) :=
  StringTransducers.rewriteBits_polytime _ _ _

theorem affineField_spec (a b k : ℕ) : affineField a b (unary k) = encNat (a * k + b) := by
  unfold affineField StringTransducers.rewriteBits
  rw [cvqcPrivate7_copies_eq_length]
  have hLen : (unary k).length = k := by simp [unary]
  rw [hLen, Nat.add_comm (a * k)]
  unfold encNat unary
  rw [List.replicate_add]

private theorem cvqcPrivate7_fixedGateFromWires_polytime {k : ℕ} (field : Fin k → Str → Str)
    (hField : ∀ j, PolyTimeComputable (field j)) (g : RealInstr k) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (w : Str) (n : ℕ) (wire : Fin k ↪ Fin n),
        (∀ i, field i w = encNat (wire i).val) → f w = PhysicalEmitter.encodeGate (g.embed wire) := by
  cases g with
  | h i =>
    let wrap := fun w : Str => false :: w
    have hWrap : PolyTimeComputable wrap := StringTransducers.prepend_polytime [false]
    refine ⟨wrap ∘ field i, hWrap.comp (hField i), fun w n wire hWire => ?_⟩
    simp [wrap, PhysicalEmitter.encodeGate, RealInstr.embed, hWire]
  | ccz i j l =>
    let wrap := fun w : Str => true :: w
    have hWrap : PolyTimeComputable wrap := StringTransducers.prepend_polytime [true]
    have hWires := (hField i).append ((hField j).append (hField l))
    refine ⟨wrap ∘ (fun w => field i w ++ (field j w ++ field l w)), hWrap.comp hWires,
      fun w n wire hWire => ?_⟩
    simp [wrap, PhysicalEmitter.encodeGate, RealInstr.embed, hWire, List.append_assoc]

/-- Serialize a fixed real-gate template given one polynomial-time unary field encoder
for each of its wire parameters. -/
theorem fixedWordFromWires_polytime {k : ℕ} (field : Fin k → Str → Str)
    (hField : ∀ j, PolyTimeComputable (field j)) (word : List (RealInstr k)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (w : Str) (n : ℕ) (wire : Fin k ↪ Fin n),
        (∀ i, field i w = encNat (wire i).val) → f w = PhysicalEmitter.encodeWord (word.map (RealInstr.embed wire)) := by
  induction word with
  | nil =>
    let f := StringTransducers.rewriteBits [] [] (fun _ => [])
    have hF : PolyTimeComputable f := StringTransducers.rewriteBits_polytime ..
    refine ⟨f, hF, fun w n wire hWire => ?_⟩
    simp [f, StringTransducers.rewriteBits, PhysicalEmitter.encodeWord]
  | cons g gs ih =>
    obtain ⟨head, hHead, hHeadSpec⟩ := cvqcPrivate7_fixedGateFromWires_polytime field hField g
    obtain ⟨tail, hTail, hTailSpec⟩ := ih
    refine ⟨fun w => head w ++ tail w, hHead.append hTail, fun w n wire hWire => ?_⟩
    change head w ++ tail w = _
    rw [hHeadSpec w n wire hWire, hTailSpec w n wire hWire]
    rfl

/-- Serialize any fixed real-gate template whose wires have a common affine shift. -/
theorem fixedShiftedWord_polytime {k : ℕ} (a b : ℕ) (word : List (RealInstr k)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (bits n : ℕ) (wire : Fin k ↪ Fin n),
        (∀ i, (wire i).val = a * bits + (b + i.val)) →
        f (unary bits) = PhysicalEmitter.encodeWord (word.map (RealInstr.embed wire)) := by
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime (fun i => affineField a (b + i.val))
    (fun _ => affineField_polytime ..) word
  refine ⟨f, hf, fun bits n wire hWire => hs (unary bits) n wire (fun i => ?_)⟩
  rw [affineField_spec, hWire]

private def cvqcPrivate7_branchWires (bits : ℕ) : Fin 5 ↪ Fin (width bits) where
  toFun i := ⟨3 * bits + (5 + i.val), by unfold width; omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    apply Fin.ext
    change 3 * bits + (5 + i.val) = 3 * bits + (5 + j.val) at h
    omega

private def cvqcPrivate7_branchTemplate (i : Fin 6) : List (RealInstr 5) := realTicketBranchWord 0 1 2 3 4 i

private theorem cvqcPrivate7_embed_czWord {m n : ℕ} (w : Fin m ↪ Fin n) (i j a : Fin m) :
    (RealInstr.czWord i j a).map (RealInstr.embed w) = RealInstr.czWord (w i) (w j) (w a) := rfl

private theorem cvqcPrivate7_branchTemplate_spec (bits : ℕ) (i : Fin 6) :
    (cvqcPrivate7_branchTemplate i).map (RealInstr.embed (cvqcPrivate7_branchWires bits)) =
      realTicketBranchWord (comparator bits ⟨3 * (bits + 1) + 2, by omega⟩)
        (data bits) (phase bits) (zero bits) (spare bits) i := by
  have h₀ : cvqcPrivate7_branchWires bits 0 = comparator bits ⟨3 * (bits + 1) + 2, by omega⟩ := by
    apply Fin.ext
    change 3 * bits + (5 + 0) = 3 * (bits + 1) + 2
    omega
  have h₁ : cvqcPrivate7_branchWires bits 1 = data bits := by
    apply Fin.ext
    change 3 * bits + (5 + 1) = 3 * (bits + 1) + 3
    omega
  have h₂ : cvqcPrivate7_branchWires bits 2 = phase bits := by
    apply Fin.ext
    change 3 * bits + (5 + 2) = 3 * (bits + 1) + 4
    omega
  have h₃ : cvqcPrivate7_branchWires bits 3 = zero bits := by
    apply Fin.ext
    change 3 * bits + (5 + 3) = 3 * (bits + 1) + 5
    omega
  have h₄ : cvqcPrivate7_branchWires bits 4 = spare bits := by
    apply Fin.ext
    change 3 * bits + (5 + 4) = 3 * (bits + 1) + 6
    omega
  fin_cases i <;> simp [cvqcPrivate7_branchTemplate, realTicketBranchWord, RealInstr.zWord, RealInstr.xWord,
    RealInstr.cxWord, cvqcPrivate7_embed_czWord, RealInstr.embed, h₀, h₁, h₂, h₃, h₄]

/-- Serialize the fixed signed branch operation at whichever precision is provided. -/
theorem branchCode_polytime (i : Fin 6) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ,
      f (unary bits) = PhysicalEmitter.encodeWord
        (realTicketBranchWord (comparator bits ⟨3 * (bits + 1) + 2, by omega⟩)
          (data bits) (phase bits) (zero bits) (spare bits) i) := by
  obtain ⟨f, hf, hs⟩ := fixedShiftedWord_polytime 3 5 (cvqcPrivate7_branchTemplate i)
  refine ⟨f, hf, fun bits => ?_⟩
  rw [hs bits _ (cvqcPrivate7_branchWires bits) (fun _ => rfl), cvqcPrivate7_branchTemplate_spec]

/-- The reversible comparator word for one ticket interval. -/
def intervalCircuit (bits : ℕ) (i : Fin 6) : List ReversibleBitGate :=
  intervalFlagGates (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)

private theorem cvqcPrivate7_interval_wires (bits : ℕ) (i : Fin 6) :
    ∀ g ∈ intervalCircuit bits i, ∀ k ∈ g.wires, k < 3 * (bits + 1) + 3 := by
  intro g hg k hk
  have h := intervalFlagGates_wires (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)
    (DyadicTickets.lowerBits_length bits i).le (DyadicTickets.upperBits_length bits i).le g hg k hk
  omega

/-- Given the interval word, compile its forward and reverse programs, and insert the
precisely placed signed branch. Every word here uses the verified concrete gate format. -/
theorem controlledCode_polytime (i : Fin 6)
    (hInterval : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
      f (unary bits) = ComparatorEmitter.encodeWord (intervalCircuit bits i)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
      f (unary bits) = PhysicalEmitter.encodeWord
        (realTicketControlledWord bits (comparator bits) (data bits) (phase bits) (zero bits) (spare bits) i) := by
  obtain ⟨int, hInt, hi⟩ := hInterval
  obtain ⟨rev, hRev, hr⟩ := GateWordReverse.reverseReversible_polytime
  obtain ⟨emit, hEmit, he⟩ := PhysicalEmitter.emitWord_polytime
  obtain ⟨branch, hBranch, hb⟩ := branchCode_polytime i
  let index₀ := affineField 3 8
  let index₁ := affineField 3 9
  let withIndices (g : Str → Str) (w : Str) := index₀ w ++ (index₁ w ++ g w)
  have hp (g : Str → Str) (hg : PolyTimeComputable g) : PolyTimeComputable (withIndices g) :=
    (affineField_polytime 3 8).append ((affineField_polytime 3 9).append hg)
  let forward := emit ∘ withIndices int
  let backward := emit ∘ withIndices (rev ∘ int)
  have hf : PolyTimeComputable forward := hEmit.comp (hp int hInt)
  have hg : PolyTimeComputable backward := hEmit.comp (hp (rev ∘ int) (hRev.comp hInt))
  refine ⟨fun w => forward w ++ (branch w ++ backward w), hf.append (hBranch.append hg), fun bits hBits => ?_⟩
  have hZero : index₀ (unary bits) = encNat (zero bits).val := by
    dsimp only [index₀]
    rw [affineField_spec]
    congr 1
  have hSpare : index₁ (unary bits) = encNat (spare bits).val := by
    dsimp only [index₁]
    rw [affineField_spec]
    congr 1
  have hIn (word : List ReversibleBitGate) (hInRange : ∀ g ∈ word, ∀ k ∈ g.wires, k < 3 * (bits + 1) + 3) :
      emit (encNat (zero bits).val ++ (encNat (spare bits).val ++ ComparatorEmitter.encodeWord word)) =
        PhysicalEmitter.encodeWord (ReversibleBitGate.compileReal (comparator bits) (zero bits) (spare bits) word) := by
    rw [← List.append_assoc]
    change emit (PhysicalEmitter.input (zero bits).val (spare bits).val word) = _
    rw [he]
    exact PhysicalEmitter.emitWord_compileReal_eq (by unfold width; omega) _ _ word hInRange
  simp only [forward, backward, withIndices, Function.comp_def, hZero, hSpare, hi bits hBits, hb, hr]
  rw [hIn _ (cvqcPrivate7_interval_wires bits i), hIn _ (fun g hg => cvqcPrivate7_interval_wires bits i g (List.mem_reverse.mp hg))]
  simp [realTicketControlledWord, intervalCircuit, PhysicalEmitter.encodeWord, List.flatMap_append, List.append_assoc]

/-- A uniform serializer for a precision-indexed H/CCZ word on the compiler layout. -/
def WordComputable (word : (bits : ℕ) → List (RealInstr (width bits))) : Prop :=
  ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
    f (unary bits) = PhysicalEmitter.encodeWord (word bits)

theorem WordComputable.append {left right : (bits : ℕ) → List (RealInstr (width bits))}
    (hLeft : WordComputable left) (hRight : WordComputable right) :
    WordComputable (fun bits => left bits ++ right bits) := by
  obtain ⟨f, hf, hs⟩ := hLeft
  obtain ⟨g, hg, ht⟩ := hRight
  exact ⟨fun w => f w ++ g w, hf.append hg, fun bits hBits => by
    simp [hs bits hBits, ht bits hBits, PhysicalEmitter.encodeWord, List.flatMap_append]⟩

theorem WordComputable.reverse {word : (bits : ℕ) → List (RealInstr (width bits))}
    (hWord : WordComputable word) : WordComputable (fun bits => (word bits).reverse) := by
  obtain ⟨f, hf, hs⟩ := hWord
  obtain ⟨rev, hRev, hr⟩ := GateWordReverse.reverseReal_polytime
  exact ⟨rev ∘ f, hRev.comp hf, fun bits hBits => by simp [hs bits hBits, hr]⟩

/-- Combine the six verified interval serializers and the fixed branch operations. -/
theorem selectCode_polytime
    (hIntervals : ∀ i : Fin 6, ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
      f (unary bits) = ComparatorEmitter.encodeWord (intervalCircuit bits i)) : WordComputable tSelectWord := by
  let branch (i : Fin 6) (bits : ℕ) :=
    realTicketControlledWord bits (comparator bits) (data bits) (phase bits) (zero bits) (spare bits) i
  have hBranch (i : Fin 6) : WordComputable (branch i) := controlledCode_polytime i (hIntervals i)
  have hJoin (ids : List (Fin 6)) : WordComputable (fun bits => ids.flatMap (fun i => branch i bits)) := by
    induction ids with
    | nil =>
      exact ⟨StringTransducers.rewriteBits [] [] (fun _ => []),
        StringTransducers.rewriteBits_polytime ..,
        fun bits _ => by simp [StringTransducers.rewriteBits, PhysicalEmitter.encodeWord]⟩
    | cons i ids ih => exact WordComputable.append (hBranch i) ih
  have hWord : tSelectWord = fun bits => (List.finRange 6).flatMap (fun i => branch i bits) := by
    funext bits
    simp only [tSelectWord, realTicketSelectorWord, List.ofFn_eq_map, List.flatMap, branch]
  rw [hWord]
  exact hJoin (List.finRange 6)

/-- Serialize the full six-way selector directly from unary precision. -/
theorem effectiveSelectCode_polytime : WordComputable tSelectWord :=
  selectCode_polytime ThresholdInterleave.comparatorFromPrecision_polytime

/-- Assemble the exact amplified T word from the ticket preparation, selector,
reflection, and sign words. Forward and adjoint words use one gate-record format. -/
theorem amplifiedCode_polytime (hPrep : WordComputable (fun bits => prepareTicketWord (tickets bits)))
    (hSelect : WordComputable tSelectWord) (hReflect : WordComputable reflectionWord)
    (hMinus : WordComputable minusWord) : WordComputable amplifiedTWord := by
  have hBlock : WordComputable tBlockWord := WordComputable.append (WordComputable.append hPrep hSelect) (WordComputable.reverse hPrep)
  exact WordComputable.append (WordComputable.append (WordComputable.append (WordComputable.append (WordComputable.append hBlock hReflect)
    (WordComputable.reverse hBlock)) hReflect) hBlock) hMinus

end QSampVerif.TicketWordAssembly

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketLayout


set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open BoundedStackExecution (paddedBank paddedBank_payload presenceWire paddedBank_presence payloadWire)

abbrev inputs (keyCap cipherCap : ℕ) := 2 * keyCap + 2 * cipherCap

/-- Two incoming plaintext classical strings are kept on separate bounded banks.
The first contains the evaluation key and the second the challenge ciphertext. -/
def inputWord (keyCap cipherCap : ℕ) (ek ct : Str) : Qubits (inputs keyCap cipherCap) :=
  Fin.addCases (paddedBank keyCap ek) (paddedBank cipherCap ct)

private abbrev cvqcPrivate8_Symbol (keyCap cipherCap : ℕ) := Bool ⊕ Fin (inputs keyCap cipherCap)

private def cvqcPrivate8_substitute {I : Type*} (read : I → Bool) : Bool ⊕ I → Bool :=
  Sum.elim id read

private def cvqcPrivate8_symbolicSelfDelim {I : Type*} (s : List (Bool ⊕ I)) : List (Bool ⊕ I) :=
  (s.flatMap fun b => [.inl true, b]) ++ [.inl false]

private def cvqcPrivate8_symbolicPad {I : Type*} (s : List (Bool ⊕ I)) : List (Bool ⊕ I) :=
  s.flatMap fun b => [.inl true, b]

private theorem cvqcPrivate8_substitute_selfDelim {I : Type*} (read : I → Bool) (s : List (Bool ⊕ I)) :
    (cvqcPrivate8_symbolicSelfDelim s).map (cvqcPrivate8_substitute read) = selfDelim (s.map (cvqcPrivate8_substitute read)) := by
  induction s with
  | nil => rfl
  | cons b s ih => simpa [cvqcPrivate8_symbolicSelfDelim, selfDelim, cvqcPrivate8_substitute] using ih

private theorem cvqcPrivate8_substitute_pad {I : Type*} (read : I → Bool) (s : List (Bool ⊕ I)) :
    (cvqcPrivate8_symbolicPad s).map (cvqcPrivate8_substitute read) = padEnc (s.map (cvqcPrivate8_substitute read)) := by
  induction s with
  | nil => rfl
  | cons b s ih => simpa [cvqcPrivate8_symbolicPad, padEnc, cvqcPrivate8_substitute] using ih

private def cvqcPrivate8_leftWire (keyCap cipherCap : ℕ) : Fin (2 * keyCap) ↪ Fin (inputs keyCap cipherCap) :=
  Fin.castAddEmb _

private def cvqcPrivate8_rightWire (keyCap cipherCap : ℕ) : Fin (2 * cipherCap) ↪ Fin (inputs keyCap cipherCap) :=
  Fin.natAddEmb _

private def cvqcPrivate8_payloadSymbols {I : Type*} {cap : ℕ} (w : Fin (2 * cap) → I)
    (length : Fin (cap + 1)) : List (Bool ⊕ I) :=
  List.ofFn fun i : Fin length.val => .inr (w (payloadWire cap ⟨i.val, by omega⟩))

private theorem cvqcPrivate8_payloadSymbols_substitute {I : Type*} {cap : ℕ} (w : Fin (2 * cap) → I)
    (read : I → Bool) (s : Str) (length : Fin (cap + 1)) (hLen : length.val = s.length)
    (hRead : ∀ i, read (w i) = paddedBank cap s i) :
    (cvqcPrivate8_payloadSymbols w length).map (cvqcPrivate8_substitute read) = s := by
  have h : ∀ i : Fin length.val, read (w (payloadWire cap ⟨i.val, by omega⟩)) = s[i.val]'(by omega) := by
    intro i
    have hi : i.val < s.length := hLen ▸ i.isLt
    rw [hRead, paddedBank_payload, List.getD_eq_getElem?_getD]
    change s[i.val]?.getD false = _
    rw [List.getElem?_eq_getElem hi]
    rfl
  rw [cvqcPrivate8_payloadSymbols, List.map_ofFn]
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hLen
  · intro i hL hR
    rw [List.getElem_ofFn]
    exact h ⟨i, by simpa [hLen] using hR⟩

private def cvqcPrivate8_symbolicPacket {keyCap cipherCap : ℕ}
    (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1)) : List (cvqcPrivate8_Symbol keyCap cipherCap) :=
  cvqcPrivate8_symbolicPad (cvqcPrivate8_symbolicSelfDelim (cvqcPrivate8_payloadSymbols (cvqcPrivate8_leftWire keyCap cipherCap) l) ++
    cvqcPrivate8_symbolicSelfDelim (cvqcPrivate8_payloadSymbols (cvqcPrivate8_rightWire keyCap cipherCap) r))

private theorem cvqcPrivate8_symbolicPacket_substitute {keyCap cipherCap : ℕ}
    (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1)) (ek ct : Str)
    (hl : l.val = ek.length) (hr : r.val = ct.length) :
    (cvqcPrivate8_symbolicPacket l r).map (cvqcPrivate8_substitute (inputWord keyCap cipherCap ek ct)) = padEnc (tup [ek, ct]) := by
  rw [cvqcPrivate8_symbolicPacket, cvqcPrivate8_substitute_pad, List.map_append, cvqcPrivate8_substitute_selfDelim, cvqcPrivate8_substitute_selfDelim,
    cvqcPrivate8_payloadSymbols_substitute _ _ ek l hl (fun i => by simp [inputWord, cvqcPrivate8_leftWire]),
    cvqcPrivate8_payloadSymbols_substitute _ _ ct r hr (fun i => by simp [inputWord, cvqcPrivate8_rightWire])]
  simp [tup]

private def cvqcPrivate8_readPresence {I : Type*} {cap : ℕ} (w : Fin (2 * cap) → I) (i : ℕ) : Option I :=
  if h : i < cap then some (w (presenceWire cap ⟨i, h⟩)) else none

private theorem cvqcPrivate8_readPresence_value {I : Type*} {cap : ℕ} (w : Fin (2 * cap) → I)
    (read : I → Bool) (s : Str) (hs : s.length ≤ cap) (i : ℕ)
    (hRead : ∀ j, read (w j) = paddedBank cap s j) :
    ((cvqcPrivate8_readPresence w i).map read).getD false = decide (i < s.length) := by
  unfold cvqcPrivate8_readPresence
  split
  · simp [hRead, paddedBank_presence]
  · simp [show ¬i < s.length by omega]

private def cvqcPrivate8_lengthGuard (length : ℕ) (prev curr : Bool) : Bool :=
  (length == 0 || prev) && !curr

private theorem cvqcPrivate8_lengthGuard_value (length actual : ℕ) :
    cvqcPrivate8_lengthGuard length (decide (length - 1 < actual)) (decide (length < actual)) =
      decide (length = actual) := by
  apply Bool.eq_iff_iff.mpr
  simp [cvqcPrivate8_lengthGuard]
  omega

/-- Four fixed presence wires check the candidate packet lengths. The fifth
lookup input is the one wire that supplies the selected slot, if it is a payload bit. -/
def slotRoute {keyCap cipherCap : ℕ} (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1)) (i : ℕ) :
    Fin 5 → Option (Fin (inputs keyCap cipherCap)) :=
  let slot := (cvqcPrivate8_symbolicPacket l r).getD i (.inl false)
  ![cvqcPrivate8_readPresence (cvqcPrivate8_leftWire keyCap cipherCap) (l.val - 1), cvqcPrivate8_readPresence (cvqcPrivate8_leftWire keyCap cipherCap) l.val,
    cvqcPrivate8_readPresence (cvqcPrivate8_rightWire keyCap cipherCap) (r.val - 1), cvqcPrivate8_readPresence (cvqcPrivate8_rightWire keyCap cipherCap) r.val,
    slot.elim (fun _ => none) some]

def slotTable {keyCap cipherCap : ℕ} (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1)) (i : ℕ)
    (rec : Fin 5 → Bool) : Bool :=
  cvqcPrivate8_lengthGuard l.val (rec 0) (rec 1) && cvqcPrivate8_lengthGuard r.val (rec 2) (rec 3) &&
    ((cvqcPrivate8_symbolicPacket l r).getD i (.inl false)).elim id (fun _ => rec 4)

/-- Exactly the candidate with the true lengths produces the padded packet bit.
All other length candidates toggle nothing. -/
theorem slotTable_input {keyCap cipherCap : ℕ} (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1))
    (i : ℕ) (ek ct : Str) (hKey : ek.length ≤ keyCap) (hCipher : ct.length ≤ cipherCap) :
    slotTable l r i (fun j => ((slotRoute l r i j).map (inputWord keyCap cipherCap ek ct)).getD false) =
      if l.val = ek.length ∧ r.val = ct.length then (padEnc (tup [ek, ct])).getD i false else false := by
  let read := inputWord keyCap cipherCap ek ct
  have hL : ∀ j, read (cvqcPrivate8_leftWire keyCap cipherCap j) = paddedBank keyCap ek j := by
    intro j
    simp [read, inputWord, cvqcPrivate8_leftWire]
  have hR : ∀ j, read (cvqcPrivate8_rightWire keyCap cipherCap j) = paddedBank cipherCap ct j := by
    intro j
    simp [read, inputWord, cvqcPrivate8_rightWire]
  let slot := (cvqcPrivate8_symbolicPacket l r).getD i (.inl false)
  change (cvqcPrivate8_lengthGuard l.val (((cvqcPrivate8_readPresence (cvqcPrivate8_leftWire keyCap cipherCap) (l.val - 1)).map read).getD false)
      (((cvqcPrivate8_readPresence (cvqcPrivate8_leftWire keyCap cipherCap) l.val).map read).getD false) &&
    cvqcPrivate8_lengthGuard r.val (((cvqcPrivate8_readPresence (cvqcPrivate8_rightWire keyCap cipherCap) (r.val - 1)).map read).getD false)
      (((cvqcPrivate8_readPresence (cvqcPrivate8_rightWire keyCap cipherCap) r.val).map read).getD false) &&
    slot.elim id (fun _ => ((slot.elim (fun _ => none) some).map read).getD false)) = _
  simp only [cvqcPrivate8_readPresence_value _ _ ek hKey _ hL, cvqcPrivate8_readPresence_value _ _ ct hCipher _ hR, cvqcPrivate8_lengthGuard_value]
  by_cases h : l.val = ek.length ∧ r.val = ct.length
  · have hSlot := congrArg (fun xs : List Bool => xs.getD i false) (cvqcPrivate8_symbolicPacket_substitute l r ek ct h.1 h.2)
    change ((cvqcPrivate8_symbolicPacket l r).map (cvqcPrivate8_substitute read)).getD i (cvqcPrivate8_substitute read (.inl false)) = _ at hSlot
    rw [List.getD_map] at hSlot
    rw [if_pos h, ← hSlot]
    simp only [h.1, h.2, decide_true, Bool.true_and]
    change slot.elim id (fun _ => ((slot.elim (fun _ => none) some).map read).getD false) = cvqcPrivate8_substitute read slot
    cases slot <;> rfl
  · simp only [if_neg h]
    rcases not_and_or.mp h with h | h
    · simp [h]
    · simp [h]

end QSampVerif.NativePacket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UnaryClippedDifference


set_option autoImplicit false

namespace QSampVerif.UnaryClippedDifference

open QAlgorithms QAlgorithms.Complexity TicketWordAssembly
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2

private inductive cvqcPrivate9_Stack | input | counter | output
  deriving DecidableEq

private instance cvqcPrivate9_instFintypeStack : Fintype cvqcPrivate9_Stack where
  elems := {.input, .counter, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate9_Label | count | discard | emit
  deriving DecidableEq

private instance cvqcPrivate9_instFintypeLabel : Fintype cvqcPrivate9_Label where
  elems := {.count, .discard, .emit}
  complete k := by cases k <;> decide

private def cvqcPrivate9_program (b : Bool) : cvqcPrivate9_Label → Stmt cvqcPrivate9_Stack cvqcPrivate9_Label
  | .count => scanUnary .input [(.counter, true)] .count (jump .discard)
  | .discard => onPop .input
      (fun _ => onPop .counter (fun _ => jump .discard) (jump .discard))
      (jump .emit)
  | .emit => sweep .counter (fun _ => [(.output, b)]) .emit .halt

private abbrev cvqcPrivate9_Config := Cfg cvqcPrivate9_Stack cvqcPrivate9_Label
private abbrev cvqcPrivate9_Run (b : Bool) (a c : cvqcPrivate9_Config) (t : ℕ) :=
  EvalsToInTime (TM2.step (cvqcPrivate9_program b)) a (some c) t

private def cvqcPrivate9_store (input counter output : Str) : Stacks cvqcPrivate9_Stack
  | .input => input
  | .counter => counter
  | .output => output

private def cvqcPrivate9_start (n m : ℕ) : cvqcPrivate9_Config := cfg .count (cvqcPrivate9_store (encNat n ++ unary m) [] [])
private def cvqcPrivate9_done (b : Bool) (n : ℕ) : cvqcPrivate9_Config := ⟨none, none, cvqcPrivate9_store [] [] (List.replicate n b)⟩

private def cvqcPrivate9_countRun (b : Bool) (n m : ℕ) :
    cvqcPrivate9_Run b (cvqcPrivate9_start n m) (cfg .discard (cvqcPrivate9_store (unary m) (unary n) [])) (n + 1) := by
  let S := cvqcPrivate9_store (encNat n ++ unary m) [] []
  have h := scanUnaryExecution (cvqcPrivate9_program b) cvqcPrivate9_Stack.input [(cvqcPrivate9_Stack.counter, true)] .count (jump .discard)
    rfl (by decide) S n (unary m) (by simp [S, cvqcPrivate9_store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate n [(cvqcPrivate9_Stack.counter, true)]).flatten
      (Function.update S cvqcPrivate9_Stack.input (unary m)) = cvqcPrivate9_store (unary m) (unary n) [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, cvqcPrivate9_store, unary]
  exact hStore ▸ h

private def cvqcPrivate9_discardOne (b : Bool) (n m : ℕ) :
    cvqcPrivate9_Run b (cfg .discard (cvqcPrivate9_store (unary (m + 1)) (unary n) []))
      (cfg .discard (cvqcPrivate9_store (unary m) (unary (n - 1)) [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate9_program b .discard) none _) = _
  rw [cvqcPrivate9_program, stepAux_onPop]
  cases n with
  | zero =>
    simp [cvqcPrivate9_store, unary, List.replicate_succ, stepAux_onPop, stepAux_jump, cfg]
    funext k
    cases k <;> rfl
  | succ n =>
    simp [cvqcPrivate9_store, unary, List.replicate_succ, stepAux_onPop, stepAux_jump, cfg]
    funext k
    cases k <;> rfl

private def cvqcPrivate9_discardRun (b : Bool) (n m : ℕ) :
    cvqcPrivate9_Run b (cfg .discard (cvqcPrivate9_store (unary m) (unary n) []))
      (cfg .emit (cvqcPrivate9_store [] (unary (n - m)) [])) (m + 1) := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.sub_zero]
    apply oneStep
    change some (stepAux (cvqcPrivate9_program b .discard) none (cvqcPrivate9_store [] (unary n) [])) = _
    rw [cvqcPrivate9_program, stepAux_onPop]
    rfl
  | succ m ih =>
    have h := thenRun (cvqcPrivate9_discardOne b n m) (ih (n - 1))
    simpa only [Nat.sub_sub, Nat.add_comm m 1, Nat.succ_eq_add_one, Nat.add_assoc] using h

private def cvqcPrivate9_emitRun (b : Bool) (n : ℕ) :
    cvqcPrivate9_Run b (cfg .emit (cvqcPrivate9_store [] (unary n) [])) (cvqcPrivate9_done b n) (n + 1) := by
  let S := cvqcPrivate9_store [] (unary n) []
  have h := sweepExecution (cvqcPrivate9_program b) cvqcPrivate9_Stack.counter (fun _ => [(cvqcPrivate9_Stack.output, b)]) .emit .halt
    rfl (by intro bit lt ht; simp at ht; subst lt; change cvqcPrivate9_Stack.output ≠ cvqcPrivate9_Stack.counter; decide) S
  have hStore : deposit ((S cvqcPrivate9_Stack.counter).flatMap (fun _ => [(cvqcPrivate9_Stack.output, b)]))
      (Function.update S cvqcPrivate9_Stack.counter []) = cvqcPrivate9_store [] [] (List.replicate n b) := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S, cvqcPrivate9_store, unary, List.flatMap_replicate]
  have hLen : (S cvqcPrivate9_Stack.counter).length + 1 = n + 1 := by simp [S, cvqcPrivate9_store, unary]
  rw [hLen, hStore] at h
  exact h

/-- Subtract two unary lengths with truncation at zero, then repeat the chosen
symbol that many times. -/
theorem subtract_polytime (b : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n m : ℕ, f (encNat n ++ unary m) = List.replicate (n - m) b := by
  let D := ℕ × ℕ
  let input (d : D) := encNat d.1 ++ unary d.2
  let output (d : D) := List.replicate (d.1 - d.2) b
  have hClock (d : D) :
      ∃ t ≤ ((input d).length + 3) ^ 2, ∃ cf : cvqcPrivate9_Config,
        (flip bind (TM2.step (cvqcPrivate9_program b)))^[t + 1] (some (cvqcPrivate9_start d.1 d.2)) = some cf ∧
          cf.l = none ∧ cf.stk .output = output d := by
    let h := thenRun (thenRun (cvqcPrivate9_countRun b d.1 d.2) (cvqcPrivate9_discardRun b d.1 d.2)) (cvqcPrivate9_emitRun b (d.1 - d.2))
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hBound : h.steps ≤ (d.1 + 1) + (d.2 + 1) + (d.1 - d.2 + 1) := h.steps_le_m
    have hLen : (input d).length = d.1 + 1 + d.2 := by simp [input, encNat, unary]; omega
    have hSmall : t ≤ 2 * ((input d).length + 3) := by omega
    refine ⟨t, ?_, cvqcPrivate9_done b (d.1 - d.2), he, rfl, rfl⟩
    rw [pow_two]
    exact hSmall.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate9_Stack) (Γ := fun _ => Bool) .input .output (cvqcPrivate9_program b) .count
    3 2 none (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro d
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate9_Stack => ([] : Str)) .input (input d) =
          cvqcPrivate9_store (encNat d.1 ++ unary d.2) [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate9_start, cfg, hInit] using hClock d)
  exact ⟨f, hf, fun n m => hs (n, m)⟩

/-- Polynomial-time conversion of two framed unary lengths to a one-hot word.
Used for the explicitly padded opcode and wire address encodings. -/
theorem oneHot_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n i : ℕ, f (tup [unary n, unary i]) =
      List.replicate i false ++ [true] ++ List.replicate (n - i - 1) false := by
  obtain ⟨diff, hDiff, hDiffSpec⟩ := subtract_polytime false
  obtain ⟨width, hWidth, hWidthSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨index, hIndex, hIndexSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  let close := affineField 1 0
  let pre := diff ∘ (fun w => close (index w))
  let post := diff ∘ (fun w => close (width w) ++ (true :: index w))
  let tail := fun w => true :: post w
  have hClose : PolyTimeComputable close := affineField_polytime _ _
  have hPre : PolyTimeComputable pre := hDiff.comp (hClose.comp hIndex)
  have hSucc : PolyTimeComputable (fun w => true :: index w) :=
    (StringTransducers.prepend_polytime [true]).comp hIndex
  have hPost : PolyTimeComputable post := hDiff.comp ((hClose.comp hWidth).append hSucc)
  have hTail : PolyTimeComputable tail := (StringTransducers.prepend_polytime [true]).comp hPost
  refine ⟨fun w => pre w ++ tail w, hPre.append hTail, fun n i => ?_⟩
  let w := tup [unary n, unary i]
  have hn : width w = unary n := hWidthSpec [] rfl _ (tup [unary i])
  have hi : index w = unary i := by simpa [w, tup] using hIndexSpec [unary n] rfl (unary i) []
  have hc (k : ℕ) : close (unary k) = encNat k := by
    unfold close
    rw [affineField_spec, Nat.one_mul, Nat.add_zero]
  have hPrefix : pre w = List.replicate i false := by
    change diff (close (index w)) = _
    rw [hi, hc, show encNat i = encNat i ++ unary 0 by simp [unary], hDiffSpec, Nat.sub_zero]
  have hSuffix : post w = List.replicate (n - i - 1) false := by
    change diff (close (width w) ++ true :: index w) = _
    rw [hn, hc, hi, ← show unary (i + 1) = true :: unary i from rfl, hDiffSpec, Nat.sub_sub]
  change pre w ++ true :: post w = _
  rw [hPrefix, hSuffix]
  simp

end QSampVerif.UnaryClippedDifference

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketCircuit


set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire)
open scoped Classical

abbrev Lengths (keyCap cipherCap : ℕ) := Fin (keyCap + 1) × Fin (cipherCap + 1)

abbrev width (keyCap cipherCap outputs : ℕ) :=
  inputs keyCap cipherCap + NativeProgramInterpreter.width outputs outputs 5

def inputWire (keyCap cipherCap outputs : ℕ) :
    Fin (inputs keyCap cipherCap) ↪ Fin (width keyCap cipherCap outputs) := Fin.castAddEmb _

def outputWire (keyCap cipherCap outputs : ℕ) : Fin outputs ↪ Fin (width keyCap cipherCap outputs) :=
  (NativeProgramInterpreter.dataWire outputs outputs 5).trans (Fin.natAddEmb _)

private def cvqcPrivate10_layout {keyCap cipherCap : ℕ} (outputs : ℕ) (p : Lengths keyCap cipherCap) :
    NativeRoutedLookup.Layout (width keyCap cipherCap outputs) (inputs keyCap cipherCap) outputs 5 :=
  NativeRoutedLookup.onBanks (fun i j => slotRoute p.1 p.2 i.val j)

private def cvqcPrivate10_candidateCircuit {keyCap cipherCap : ℕ} (outputs : ℕ) (p : Lengths keyCap cipherCap) :
    Layered (width keyCap cipherCap outputs) :=
  NativeRoutedLookup.circuit (cvqcPrivate10_layout outputs p) (fun i => slotTable p.1 p.2 i.val)

private def cvqcPrivate10_choices (keyCap cipherCap : ℕ) : List (Lengths keyCap cipherCap) :=
  (List.finRange (keyCap + 1)).product (List.finRange (cipherCap + 1))

/-- A fixed native circuit reconstructs the exact first prover packet after
the CPA challenger supplies its two strings in separate rounds. -/
def circuit (keyCap cipherCap outputs : ℕ) : Layered (width keyCap cipherCap outputs) :=
  (cvqcPrivate10_choices keyCap cipherCap).flatMap (cvqcPrivate10_candidateCircuit outputs)

theorem circuit_valid (keyCap cipherCap outputs : ℕ) : ∀ l ∈ circuit keyCap cipherCap outputs, LayerOk l := by
  intro l hl
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hl
  exact NativeRoutedLookup.circuit_valid _ _ l hp

theorem circuit_numInstr_le (keyCap cipherCap outputs : ℕ) :
    numInstr (circuit keyCap cipherCap outputs) ≤
      (keyCap + 1) * (cipherCap + 1) * (outputs * 1902058) := by
  have hCandidate (p : Lengths keyCap cipherCap) : numInstr (cvqcPrivate10_candidateCircuit outputs p) ≤ outputs * 1902058 := by
    have h := NativeRoutedLookup.circuit_numInstr_le (cvqcPrivate10_layout outputs p) (fun i => slotTable p.1 p.2 i.val)
    refine h.trans ?_
    norm_num [Nat.mul_assoc]
    omega
  have hList (ps : List (Lengths keyCap cipherCap)) :
      numInstr (ps.flatMap (cvqcPrivate10_candidateCircuit outputs)) ≤ ps.length * (outputs * 1902058) := by
    induction ps with
    | nil => simp [numInstr]
    | cons p ps ih =>
      have hl := hCandidate p
      simp only [List.flatMap_cons, numInstr, List.map_append, List.sum_append, List.length_cons, Nat.add_mul] at *
      omega
  have hc := hList (cvqcPrivate10_choices keyCap cipherCap)
  change numInstr (circuit keyCap cipherCap outputs) ≤ _ at hc
  have hLen : (cvqcPrivate10_choices keyCap cipherCap).length = (keyCap + 1) * (cipherCap + 1) :=
    (List.length_product (List.finRange (keyCap + 1)) (List.finRange (cipherCap + 1))).trans (by simp)
  rw [hLen] at hc
  exact hc

private theorem cvqcPrivate10_input_offOutput (keyCap cipherCap outputs : ℕ)
    (i : Fin (inputs keyCap cipherCap)) (j : Fin outputs) :
    inputWire keyCap cipherCap outputs i ≠ outputWire keyCap cipherCap outputs j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = inputs keyCap cipherCap + j.val at he
  have hi := i.isLt
  omega

private theorem cvqcPrivate10_record_offOutput (keyCap cipherCap outputs : ℕ) (i : Fin outputs) (b : Fin 5) (j : Fin outputs) :
    (Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i b) ≠
      outputWire keyCap cipherCap outputs j := by
  intro h
  have he := congrArg Fin.val h
  change inputs keyCap cipherCap + (outputs + i.val * 5 + b.val) = inputs keyCap cipherCap + j.val at he
  have hj := j.isLt
  omega

private abbrev cvqcPrivate10_packetWord (outputs : ℕ) (ek ct : Str) : Qubits outputs :=
  fun i => (padEnc (tup [ek, ct])).getD i.val false

variable {keyCap cipherCap outputs : ℕ}

private def cvqcPrivate10_actualLengths {ek ct : Str} (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap) :
    Lengths keyCap cipherCap := (⟨ek.length, by omega⟩, ⟨ct.length, by omega⟩)

private noncomputable def cvqcPrivate10_writePacket (ek ct : Str) (x : Qubits (width keyCap cipherCap outputs)) :
    Qubits (width keyCap cipherCap outputs) :=
  Steane.replaceBits (outputWire keyCap cipherCap outputs) x
    (fun i => xor (x (outputWire keyCap cipherCap outputs i)) (cvqcPrivate10_packetWord outputs ek ct i))

private theorem cvqcPrivate10_candidate_toggle {ek ct : Str} (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap)
    (p : Lengths keyCap cipherCap) (x : Qubits (width keyCap cipherCap outputs))
    (hInput : x ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct)
    (hRecords : ∀ i j, x ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i j)) = false) :
    NativeRoutedLookup.toggle (cvqcPrivate10_layout outputs p) (fun i => slotTable p.1 p.2 i.val) x =
      if p = cvqcPrivate10_actualLengths hs ht then cvqcPrivate10_writePacket ek ct x else x := by
  have hRec (i : Fin outputs) : NativeRoutedLookup.record (cvqcPrivate10_layout outputs p) x i =
      fun j => ((slotRoute p.1 p.2 i.val j).map (inputWord keyCap cipherCap ek ct)).getD false := by
    funext j
    exact (NativeRoutedLookup.onBanks_record _ _ hRecords i j).trans
      (congrArg (fun u => ((slotRoute p.1 p.2 i.val j).map u).getD false) hInput)
  have hEq : (p.1.val = ek.length ∧ p.2.val = ct.length) ↔ p = cvqcPrivate10_actualLengths hs ht := by
    constructor
    · rintro ⟨ha, hb⟩
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  change Steane.replaceBits (outputWire keyCap cipherCap outputs) x
    (fun i => xor (x (outputWire keyCap cipherCap outputs i))
      (slotTable p.1 p.2 i.val (NativeRoutedLookup.record (cvqcPrivate10_layout outputs p) x i))) = _
  simp only [hRec, slotTable_input _ _ _ _ _ hs ht, hEq]
  by_cases h : p = cvqcPrivate10_actualLengths hs ht
  · simp only [h, if_true, cvqcPrivate10_writePacket]
  · simp only [if_neg h, Bool.xor_false]
    exact Steane.replaceBits_restrict _ _

private theorem cvqcPrivate10_run_choices {ek ct : Str} (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap)
    (x : Qubits (width keyCap cipherCap outputs))
    (hInput : x ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct)
    (hRecords : ∀ i j, x ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i j)) = false)
    (hClean : ¬NativeProgramInterpreter.dirty (x ∘ Fin.natAddEmb (inputs keyCap cipherCap)))
    (ps : List (Lengths keyCap cipherCap)) (hNo : ps.Nodup) :
    runLayered (ps.flatMap (cvqcPrivate10_candidateCircuit outputs)) (basisAmplitudes x) =
      basisAmplitudes (if cvqcPrivate10_actualLengths hs ht ∈ ps then cvqcPrivate10_writePacket ek ct x else x) := by
  induction ps generalizing x with
  | nil => simp [runLayered]
  | cons p ps ih =>
    rcases List.nodup_cons.mp hNo with ⟨hpNo, hps⟩
    have hAppend (a b : Layered (width keyCap cipherCap outputs)) (ψ : QState (width keyCap cipherCap outputs)) :
        runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
    have hCleanP : ¬NativeRoutedLookup.dirty (cvqcPrivate10_layout outputs p) x := hClean
    rw [List.flatMap_cons, hAppend, cvqcPrivate10_candidateCircuit, NativeRoutedLookup.run_basis _ _ _ hCleanP,
      cvqcPrivate10_candidate_toggle hs ht p x hInput hRecords]
    by_cases hp : p = cvqcPrivate10_actualLengths hs ht
    · subst p
      let p := cvqcPrivate10_actualLengths hs ht
      have hi : cvqcPrivate10_writePacket ek ct x ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct := by
        rw [← hInput]
        funext j
        change cvqcPrivate10_writePacket ek ct x (inputWire keyCap cipherCap outputs j) = x (inputWire keyCap cipherCap outputs j)
        unfold cvqcPrivate10_writePacket
        exact Steane.replaceBits_outside (outputWire keyCap cipherCap outputs) _ _ _
          (fun ⟨i, he⟩ => cvqcPrivate10_input_offOutput _ _ _ j i he.symm)
      have hr (i b) :
          cvqcPrivate10_writePacket ek ct x ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i b)) = false := by
        unfold cvqcPrivate10_writePacket
        rw [Steane.replaceBits_outside (outputWire keyCap cipherCap outputs) _ _ _
          (fun ⟨j, he⟩ => cvqcPrivate10_record_offOutput _ _ _ i b j he.symm), hRecords]
      have hd : ¬NativeRoutedLookup.dirty (cvqcPrivate10_layout outputs p) (cvqcPrivate10_writePacket ek ct x) := by
        have h := NativeRoutedLookup.toggle_dirty (cvqcPrivate10_layout outputs p) (fun i => slotTable p.1 p.2 i.val) x
        rw [cvqcPrivate10_candidate_toggle hs ht p x hInput hRecords, if_pos rfl] at h
        exact fun he => hClean (h.mp he)
      simp only [if_true, List.mem_cons, true_or]
      rw [ih _ hi hr hd hps, if_neg hpNo]
    · rw [if_neg hp, ih _ hInput hRecords hClean hps]
      simp [List.mem_cons, Ne.symm hp]

/-- With initialized records and scratch, the full circuit writes exactly the
packet that the literal verifier would load into the prover's first invocation. -/
theorem run_basis {ek ct : Str} (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap)
    (x : Qubits (width keyCap cipherCap outputs))
    (hInput : x ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct)
    (hRecords : ∀ i j, x ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i j)) = false)
    (hClean : ¬NativeProgramInterpreter.dirty (x ∘ Fin.natAddEmb (inputs keyCap cipherCap))) :
    runLayered (circuit keyCap cipherCap outputs) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (outputWire keyCap cipherCap outputs) x
        (fun i => xor (x (outputWire keyCap cipherCap outputs i)) ((padEnc (tup [ek, ct])).getD i.val false))) := by
  have hNo : (cvqcPrivate10_choices keyCap cipherCap).Nodup := List.Nodup.product (List.nodup_finRange _) (List.nodup_finRange _)
  have hMem : cvqcPrivate10_actualLengths hs ht ∈ cvqcPrivate10_choices keyCap cipherCap := by
    exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  simpa only [circuit, if_pos hMem, cvqcPrivate10_writePacket] using
    cvqcPrivate10_run_choices hs ht x hInput hRecords hClean (cvqcPrivate10_choices keyCap cipherCap) hNo

end QSampVerif.NativePacket

end


