-- Prove2me | Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
-- name    : CVQC_QuantumCircuits_0e8aa9c30b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T17:12:02.966943+00:00
-- url     : https://prove2.me/theorems/63598e90-9053-5137-8814-7fe0a79167c6
-- title:
--   Native routing, ticket registers, and encoded transcript readout
-- statement:
--   Ticket intervals, routed wire lookup, and stream encoders supply the controls and readouts of the real native circuit. The definitions and lemmas describe their action on basis states, their classical fibers and report suppression, and the native preparation of EPR pairs.
--
--   Lean source files are [Lem_QSampVerif_TicketIntervals](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketIntervals.lean), [Lem_QSampVerif_TicketWirePreparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketWirePreparation.lean), [Lem_QSampVerif_NativeParallelLookup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeParallelLookup.lean), [Lem_QSampVerif_NativeWireGather](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeWireGather.lean), [Lem_QSampVerif_RealClifford](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealClifford.lean), [Lem_QSampVerif_NativeRoutedLookup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRoutedLookup.lean), [Lem_QSampVerif_RealTBlockEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealTBlockEncoding.lean), [Lem_QSampVerif_RealTicketSelector](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealTicketSelector.lean), [Lem_QSampVerif_NativeRoutedLookupBasis](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRoutedLookupBasis.lean), [Lem_QSampVerif_TupleFieldEmitter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TupleFieldEmitter.lean), [Lem_QSampVerif_RepeatEmitter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RepeatEmitter.lean), [Lem_QSampVerif_NativeClassicalFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeClassicalFiber.lean), [Lem_QSampVerif_NativeProgrammableReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeProgrammableReadout.lean), [Lem_QSampVerif_TranscriptFieldSelector](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TranscriptFieldSelector.lean), [Lem_QSampVerif_TupleSharedHeader](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TupleSharedHeader.lean), [Lem_QSampVerif_NativeForgottenReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeForgottenReport.lean), [Lem_QSampVerif_NativeControlledWord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeControlledWord.lean), [Lem_QSampVerif_NativeEPR](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeEPR.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketIntervals.lean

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
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_2b.hex_22.Def_CVQC_ExistingTheory_ebceed0806
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_67.hex_3b.Def_QSampVerif_tup
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime
import Definitions.hex_6d.hex_ac.Def_QSampVerif_E261ClockStackGrowth
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_26.hex_75.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TicketIntervals


set_option autoImplicit false

namespace QSampVerif

/-- Encode a fixed-width integer threshold in little-endian order. -/
def thresholdBits (width number : ℕ) : List Bool :=
  List.ofFn (fun i : Fin width => number.testBit i)

@[simp] theorem thresholdBits_length (width number : ℕ) :
    (thresholdBits width number).length = width := List.length_ofFn

theorem thresholdNumber_thresholdBits (width number : ℕ) (hNumber : number < 2 ^ width) :
    thresholdNumber (thresholdBits width number) = number := by
  induction width generalizing number with
  | zero =>
    have h : number = 0 := by simpa using hNumber
    subst number
    rfl
  | succ width ih =>
    have hDiv : number / 2 < 2 ^ width :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hNumber)
    have hBit : (number.testBit 0).toNat = number % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [pow_zero, Nat.div_one]
      obtain h | h := Nat.mod_two_eq_zero_or_one number <;> simp [h]
    rw [thresholdBits, List.ofFn_succ, thresholdNumber]
    change (number.testBit 0).toNat +
      2 * thresholdNumber (List.ofFn fun i : Fin width => number.testBit (i + 1)) = number
    simp_rw [← Nat.testBit_div_two]
    rw [← thresholdBits, ih _ hDiv, hBit, Nat.mod_add_div]

theorem ticketNumber_list_ofFn (s : ℕ → Bool) (start width : ℕ) :
    ticketNumber s start width = thresholdNumber (List.ofFn fun i : Fin width => s (start + i)) := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    rw [List.ofFn_succ, ticketNumber, thresholdNumber, ih]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have hIndex (i : Fin width) : start + 1 + (i : ℕ) = start + ((i : ℕ) + 1) := by omega
    simp only [hIndex]

theorem ticketNumber_lt (s : ℕ → Bool) (start width : ℕ) :
    ticketNumber s start width < 2 ^ width := by
  induction width generalizing start with
  | zero => simp [ticketNumber]
  | succ width ih =>
    rw [ticketNumber, pow_succ]
    have hTail := ih (start + 1)
    cases s start <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem ticketNumber_succ_width (s : ℕ → Bool) (start width : ℕ) :
    ticketNumber s start (width + 1) =
      ticketNumber s start width + 2 ^ width * (s (start + width)).toNat := by
  induction width generalizing start with
  | zero => simp [ticketNumber]
  | succ width ih =>
    change (s start).toNat + 2 * ticketNumber s (start + 1) (width + 1) =
      (s start).toNat + 2 * ticketNumber s (start + 1) width +
        2 ^ (width + 1) * (s (start + (width + 1))).toNat
    rw [ih, pow_succ]
    rw [show start + 1 + width = start + (width + 1) by omega]
    ring

theorem ticketNumber_high_zero (s : ℕ → Bool) (start width : ℕ)
    (h : s (start + width) = false) :
    ticketNumber s start (width + 1) = ticketNumber s start width := by
  simp [ticketNumber_succ_width, h]

/-- Decode a list of bits given as a basis assignment. -/
def ticketOfBits (width : ℕ) (x : Fin width → Bool) : Fin (2 ^ width) :=
  let s (i : ℕ) := if h : i < width then x ⟨i, h⟩ else false
  ⟨ticketNumber s 0 width, ticketNumber_lt s 0 width⟩

theorem ticketOfBits_val (width : ℕ) (x : Fin width → Bool) :
    (ticketOfBits width x).val = thresholdNumber (List.ofFn x) := by
  simp only [ticketOfBits, ticketNumber_list_ofFn, Nat.zero_add, Fin.isLt, dif_pos]

theorem ticketOfBits_restrict (width : ℕ) (s : ℕ → Bool) :
    (ticketOfBits width (fun i => s i)).val = ticketNumber s 0 width := by
  rw [ticketOfBits_val, ticketNumber_list_ofFn]
  simp only [Nat.zero_add]

theorem ticketOfBits_testBit (width : ℕ) (t : Fin (2 ^ width)) :
    ticketOfBits width (fun i => t.val.testBit i) = t := by
  apply Fin.ext
  rw [ticketOfBits_val]
  exact thresholdNumber_thresholdBits width t.val t.isLt

/-- Every basis assignment corresponds to one integer ticket, and vice versa. -/
def ticketEquiv (width : ℕ) : (Fin width → Bool) ≃ Fin (2 ^ width) where
  toFun := ticketOfBits width
  invFun t i := t.val.testBit i
  right_inv := ticketOfBits_testBit width
  left_inv x := by
    have hBijective : Function.Bijective (ticketOfBits width) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨fun t => ⟨_, ticketOfBits_testBit width t⟩, by simp⟩
    exact hBijective.1 (ticketOfBits_testBit width (ticketOfBits width x))

namespace DyadicTickets

/-- The sum of sizes strictly before the specified endpoint. -/
def prefixSize {n : ℕ} (size : Fin n → ℕ) (j : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < j then size i else 0

@[simp] theorem prefixSize_zero {n : ℕ} (size : Fin n → ℕ) : prefixSize size 0 = 0 := by
  simp [prefixSize]

@[simp] theorem prefixSize_all {n : ℕ} (size : Fin n → ℕ) :
    prefixSize size n = ∑ i, size i := by
  simp [prefixSize]

theorem prefixSize_mono {n : ℕ} (size : Fin n → ℕ) : Monotone (prefixSize size) := by
  intro j k hjk
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i.val < j
  · rw [if_pos h, if_pos (h.trans_le hjk)]
  · simp [h]

theorem prefixSize_succ {n : ℕ} (size : Fin n → ℕ) (i : Fin n) :
    prefixSize size (i.val + 1) = prefixSize size i.val + size i := by
  simp only [prefixSize]
  calc
    _ = ∑ j : Fin n, ((if j.val < i.val then size j else 0) +
        (if j = i then size j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j.val i.val with h | h | h
      · have hNe : j ≠ i := fun e => h.ne (congrArg Fin.val e)
        simp [h, hNe, h.trans (Nat.lt_succ_self i.val)]
      · have hEq : j = i := Fin.ext h
        subst j
        simp
      · have hNe : j ≠ i := fun e => h.ne' (congrArg Fin.val e)
        simp [h.not_gt, hNe, (Nat.succ_le_of_lt h).not_gt]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- The inclusive lower endpoint for one of the six intervals. -/
def lower (bits : ℕ) (i : Fin 6) : ℕ := prefixSize (sizes bits) i.val

/-- The exclusive upper endpoint for one of the six intervals. -/
def upper (bits : ℕ) (i : Fin 6) : ℕ := prefixSize (sizes bits) (i.val + 1)

theorem upper_eq_lower_add (bits : ℕ) (i : Fin 6) :
    upper bits i = lower bits i + sizes bits i := prefixSize_succ (sizes bits) i

theorem upper_le (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6) :
    upper bits i ≤ 2 ^ bits := by
  have h := prefixSize_mono (sizes bits) (Nat.succ_le_of_lt i.isLt)
  simpa [upper, sizes_sum bits hbits] using h

/-- An extra high bit represents the exclusive endpoint of the last interval. -/
def lowerBits (bits : ℕ) (i : Fin 6) : List Bool := thresholdBits (bits + 1) (lower bits i)

/-- An extra high bit represents the exclusive endpoint of the last interval. -/
def upperBits (bits : ℕ) (i : Fin 6) : List Bool := thresholdBits (bits + 1) (upper bits i)

@[simp] theorem lowerBits_length (bits : ℕ) (i : Fin 6) :
    (lowerBits bits i).length = bits + 1 := thresholdBits_length _ _

@[simp] theorem upperBits_length (bits : ℕ) (i : Fin 6) :
    (upperBits bits i).length = bits + 1 := thresholdBits_length _ _

@[simp] theorem thresholdNumber_upperBits (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6) :
    thresholdNumber (upperBits bits i) = upper bits i := by
  apply thresholdNumber_thresholdBits
  have h := upper_le bits hbits i
  have hPos := Nat.two_pow_pos bits
  rw [pow_succ]
  omega

@[simp] theorem thresholdNumber_lowerBits (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6) :
    thresholdNumber (lowerBits bits i) = lower bits i := by
  apply thresholdNumber_thresholdBits
  have h := upper_le bits hbits i
  rw [upper_eq_lower_add] at h
  have hPos := Nat.two_pow_pos bits
  rw [pow_succ]
  omega

/-- The half-open interval selecting branch `i`. -/
def inInterval (bits : ℕ) (i : Fin 6) (ticket : ℕ) : Prop :=
  lower bits i ≤ ticket ∧ ticket < upper bits i

instance (bits : ℕ) (i : Fin 6) (ticket : ℕ) : Decidable (inInterval bits i ticket) :=
  inferInstanceAs (Decidable (lower bits i ≤ ticket ∧ ticket < upper bits i))

private theorem cvqcPrivate1_exists_end (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) :
    ∃ j, t.val < prefixSize (sizes bits) j := by
  refine ⟨6, ?_⟩
  rw [prefixSize_all, sizes_sum bits hbits]
  exact t.isLt

private theorem cvqcPrivate1_first_end_bounds (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) :
    0 < Nat.find (cvqcPrivate1_exists_end bits hbits t) ∧ Nat.find (cvqcPrivate1_exists_end bits hbits t) ≤ 6 := by
  constructor
  · have h := Nat.find_spec (cvqcPrivate1_exists_end bits hbits t)
    by_contra! hZero
    have hEq : Nat.find (cvqcPrivate1_exists_end bits hbits t) = 0 := by omega
    rw [hEq, prefixSize_zero] at h
    omega
  · apply Nat.find_min'
    rw [prefixSize_all, sizes_sum bits hbits]
    exact t.isLt

/-- The unique branch at a ticket, found by the first endpoint above the ticket. -/
def interval (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) : Fin 6 :=
  ⟨Nat.find (cvqcPrivate1_exists_end bits hbits t) - 1, by
    have h := cvqcPrivate1_first_end_bounds bits hbits t
    omega⟩

theorem interval_spec (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) :
    inInterval bits (interval bits hbits t) t.val := by
  have hPos := (cvqcPrivate1_first_end_bounds bits hbits t).1
  change prefixSize (sizes bits) (Nat.find (cvqcPrivate1_exists_end bits hbits t) - 1) ≤ t.val ∧
    t.val < prefixSize (sizes bits) (Nat.find (cvqcPrivate1_exists_end bits hbits t) - 1 + 1)
  rw [Nat.sub_add_cancel hPos]
  exact ⟨Nat.le_of_not_gt (Nat.find_min (cvqcPrivate1_exists_end bits hbits t) (by omega)),
    Nat.find_spec (cvqcPrivate1_exists_end bits hbits t)⟩

theorem inInterval_unique {bits ticket : ℕ} {i j : Fin 6}
    (hi : inInterval bits i ticket) (hj : inInterval bits j ticket) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hEnd : upper bits i ≤ lower bits j :=
      prefixSize_mono (sizes bits) (Nat.succ_le_of_lt h)
    exact (hi.2.not_ge (hEnd.trans hj.1)).elim
  · exact h
  · have hEnd : upper bits j ≤ lower bits i :=
      prefixSize_mono (sizes bits) (Nat.succ_le_of_lt h)
    exact (hj.2.not_ge (hEnd.trans hi.1)).elim

theorem interval_eq_iff (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) (i : Fin 6) :
    interval bits hbits t = i ↔ inInterval bits i t.val := by
  constructor
  · rintro rfl
    exact interval_spec bits hbits t
  · exact inInterval_unique (interval_spec bits hbits t)

theorem existsUnique_interval (bits : ℕ) (hbits : 1 ≤ bits) (t : Fin (2 ^ bits)) :
    ∃! i : Fin 6, inInterval bits i t.val :=
  ⟨interval bits hbits t, interval_spec bits hbits t,
    fun _ hi => inInterval_unique hi (interval_spec bits hbits t)⟩

/-- The finite set of tickets selecting one branch. -/
def tickets (bits : ℕ) (i : Fin 6) : Finset (Fin (2 ^ bits)) :=
  Finset.univ.filter (fun t => inInterval bits i t.val)

@[simp] theorem mem_tickets {bits : ℕ} {i : Fin 6} {t : Fin (2 ^ bits)} :
    t ∈ tickets bits i ↔ inInterval bits i t.val := by simp [tickets]

theorem tickets_card (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6) :
    (tickets bits i).card = sizes bits i := by
  have hCard : (tickets bits i).card = (Finset.Ico (lower bits i) (upper bits i)).card := by
    apply Finset.card_bij (fun t _ => t.val)
    · intro t ht
      exact Finset.mem_Ico.mpr (mem_tickets.mp ht)
    · intro t _ u _ h
      exact Fin.ext h
    · intro n hn
      have h := Finset.mem_Ico.mp hn
      exact ⟨⟨n, h.2.trans_le (upper_le bits hbits i)⟩, mem_tickets.mpr h, rfl⟩
  rw [hCard, Nat.card_Ico, upper_eq_lower_add, Nat.add_sub_cancel_left]

/-- Group the ticket sum by selected branch, with the exact multiplicity of each branch. -/
theorem sum_interval {E : Type*} [AddCommMonoid E] (bits : ℕ) (hbits : 1 ≤ bits)
    (f : Fin 6 → E) :
    (∑ t : Fin (2 ^ bits), f (interval bits hbits t)) = ∑ i, sizes bits i • f i := by
  rw [← Finset.sum_fiberwise Finset.univ (interval bits hbits)
    (fun t => f (interval bits hbits t))]
  apply Finset.sum_congr rfl
  intro i _
  have hFiber : (Finset.univ.filter fun t => interval bits hbits t = i) = tickets bits i := by
    ext t
    simp [interval_eq_iff]
  rw [hFiber, ← tickets_card bits hbits i, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(interval_eq_iff bits hbits t i).mpr (mem_tickets.mp ht)]

/-- Group the sum over qubit basis assignments by selected branch. -/
theorem sum_interval_bits {E : Type*} [AddCommMonoid E] (bits : ℕ) (hbits : 1 ≤ bits)
    (f : Fin 6 → E) :
    (∑ x : Fin bits → Bool, f (interval bits hbits (ticketOfBits bits x))) =
      ∑ i, sizes bits i • f i := by
  calc
    _ = ∑ t : Fin (2 ^ bits), f (interval bits hbits t) :=
      Fintype.sum_equiv (ticketEquiv bits) _ _ (fun _ => rfl)
    _ = _ := sum_interval bits hbits f

/-- The reversible interval flag uses one clean high ticket bit and decodes the
half-open interval of the original ticket. -/
theorem intervalFlagGates_ticket_result (bits : ℕ) (hbits : 1 ≤ bits) (i : Fin 6)
    (s : ℕ → Bool) (hHigh : s bits = false)
    (hClean : ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → s j = false) :
    ReversibleBitGate.run (intervalFlagGates (bits + 1) (lowerBits bits i) (upperBits bits i)) s
      (3 * (bits + 1) + 2) = decide (inInterval bits i (ticketNumber s 0 bits)) := by
  rw [intervalFlagGates_result _ _ _ _ (lowerBits_length bits i) (upperBits_length bits i) hClean,
    thresholdNumber_lowerBits bits hbits i, thresholdNumber_upperBits bits hbits i,
    ticketNumber_high_zero s 0 bits (by simpa using hHigh)]
  rfl

end DyadicTickets

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TicketWirePreparation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- The basis of the spectator wires outside the ticket register. -/
abbrev TicketSpectators {b n : ℕ} (wires : Fin b ↪ Fin n) :=
  {j : Fin n // j ∉ Set.range wires} → Bool

/-- Reorder the full register into spectator and ticket basis coordinates. -/
noncomputable def ticketWireBasisEquiv {b n : ℕ} (wires : Fin b ↪ Fin n) :
    Qubits n ≃ TicketSpectators wires × Qubits b :=
  (wireSubsetBasisEquiv wires).trans (Equiv.prodComm _ _)

@[simp] theorem ticketWireBasisEquiv_snd {b n : ℕ} (wires : Fin b ↪ Fin n) (x : Qubits n) (j : Fin b) :
    (ticketWireBasisEquiv wires x).2 j = x (wires j) := rfl

/-- Implement ticket preparation on the selected ambient wires. -/
def prepareTicketWord {b n : ℕ} (wires : Fin b ↪ Fin n) : List (RealInstr n) :=
  (ticketHadamardWord b).map (RealInstr.embed wires)

@[simp] theorem prepareTicketWord_length {b n : ℕ} (wires : Fin b ↪ Fin n) :
    (prepareTicketWord wires).length = b := by
  simp [prepareTicketWord, length_ticketHadamardWord]

theorem prepareTicketWord_distinct {b n : ℕ} (wires : Fin b ↪ Fin n) :
    ∀ g ∈ prepareTicketWord wires, g.DistinctWires := by
  simp [prepareTicketWord, ticketHadamardWord, List.mem_map, RealInstr.embed, RealInstr.DistinctWires]

theorem prepareTicketWord_wordMatrix {b n : ℕ} (wires : Fin b ↪ Fin n) :
    let e := ticketWireBasisEquiv wires
    RealInstr.wordMatrix (prepareTicketWord wires) =
      (ticketRegisterMap (RealInstr.wordMatrix (ticketHadamardWord b))).submatrix e e := by
  dsimp only
  rw [prepareTicketWord, RealInstr.wordMatrix_embed]
  rfl

theorem unprepareTicketWord_wordMatrix {b n : ℕ} (wires : Fin b ↪ Fin n) :
    let e := ticketWireBasisEquiv wires
    RealInstr.wordMatrix (prepareTicketWord wires).reverse =
      (ticketRegisterMap (RealInstr.wordMatrix (ticketHadamardWord b)))ᴴ.submatrix e e := by
  dsimp only
  rw [RealInstr.wordMatrix_reverse, prepareTicketWord_wordMatrix, Matrix.conjTranspose_submatrix]

/-- Initialize the ticket register in an arbitrary state on selected ambient wires.
All other wires remain in their given joint state. -/
noncomputable def ticketWireInclusion {b n : ℕ} (wires : Fin b ↪ Fin n) (f : Qubits b → ℝ) :
    Matrix (Qubits n) (TicketSpectators wires) ℝ :=
  (ticketInclusion f).submatrix (ticketWireBasisEquiv wires) id

theorem prepareTicketWord_mul_ticketWireInclusion {b n : ℕ} (wires : Fin b ↪ Fin n)
    (f : Qubits b → ℝ) :
    RealInstr.wordMatrix (prepareTicketWord wires) * ticketWireInclusion wires f =
      ticketWireInclusion wires (RealInstr.wordMatrix (ticketHadamardWord b) *ᵥ f) := by
  rw [prepareTicketWord_wordMatrix, ticketWireInclusion, Matrix.submatrix_mul_equiv,
    ticketRegisterMap_mul_ticketInclusion]
  rfl

/-- The preparation sends a zero ticket register to the uniform amplitudes independently
of the spectator state. -/
theorem prepareTicketWord_zero_to_uniform {b n : ℕ} (wires : Fin b ↪ Fin n) :
    RealInstr.wordMatrix (prepareTicketWord wires) *
        ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0) =
      ticketWireInclusion wires (fun _ => ((Real.sqrt 2)⁻¹ : ℝ) ^ b) := by
  rw [prepareTicketWord_mul_ticketWireInclusion]
  congr 1
  funext t
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ticketHadamardWord_matrix_zero]

/-- Compress any ambient selector between preparation and unpreparation. The selector is
expressed in spectator and ticket coordinates, so its verified actions on ancillary subspaces
can be supplied directly. -/
theorem prepareSelectUnprepare_compress {b n : ℕ} (wires : Fin b ↪ Fin n)
    (select : List (RealInstr n)) :
    let e := ticketWireBasisEquiv wires
    let J₀ := ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)
    let Jflat := ticketInclusion (α := TicketSpectators wires) (fun _ : Qubits b => ((Real.sqrt 2)⁻¹ : ℝ) ^ b)
    J₀ᴴ * RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse) * J₀ =
      Jflatᴴ * (RealInstr.wordMatrix select).submatrix e.symm e.symm * Jflat := by
  let e := ticketWireBasisEquiv wires
  let J₀ := ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)
  let Jflat := ticketInclusion (α := TicketSpectators wires) (fun _ : Qubits b => ((Real.sqrt 2)⁻¹ : ℝ) ^ b)
  let H := RealInstr.wordMatrix (prepareTicketWord wires)
  let S := RealInstr.wordMatrix select
  change J₀ᴴ * RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse) *
    J₀ = Jflatᴴ * S.submatrix e.symm e.symm * Jflat
  simp only [RealInstr.wordMatrix_append, RealInstr.wordMatrix_reverse]
  change J₀ᴴ * (Hᴴ * (S * H)) * J₀ = _
  have hPrep : H * J₀ = Jflat.submatrix e id := prepareTicketWord_zero_to_uniform wires
  calc
    _ = (H * J₀)ᴴ * S * (H * J₀) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hPrep, Matrix.conjTranspose_submatrix]
      have hS : S = (S.submatrix e.symm e.symm).submatrix e e := by
        simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
      nth_rw 1 [hS]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

private theorem cvqcPrivate2_compress_submatrix_columns {α β γ : Type*}
    [Fintype β] (J : Matrix β γ ℝ) (U : Matrix β β ℝ) (k : α → γ) :
    (J.submatrix id k)ᴴ * U * J.submatrix id k = (Jᴴ * U * J).submatrix k k := by
  rw [Matrix.conjTranspose_submatrix]
  calc
    _ = Jᴴ.submatrix k (Equiv.refl _) * U.submatrix (Equiv.refl _) (Equiv.refl _) *
        J.submatrix (Equiv.refl _) k := rfl
    _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- A normalized ticket state initializes the ambient workspace isometrically. -/
theorem ticketWireInclusion_conjTranspose_mul_self {b n : ℕ} (wires : Fin b ↪ Fin n)
    (f : Qubits b → ℝ) (hf : (∑ t, (f t) ^ 2) = 1) :
    (ticketWireInclusion wires f)ᴴ * ticketWireInclusion wires f = 1 := by
  rw [ticketWireInclusion, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, ticketInclusion_conjTranspose_mul_self f hf]

/-- The restricted data inclusion with zero ticket bits is an isometry. -/
theorem ticketWireInclusion_zero_clean_isometry {b n : ℕ} (wires : Fin b ↪ Fin n)
    {α : Type*} [DecidableEq α] (k : α ↪ TicketSpectators wires) :
    let J := (ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)).submatrix id k
    Jᴴ * J = 1 := by
  let f := fun t : Qubits b => if t = (fun _ => false) then (1 : ℝ) else 0
  let J := ticketWireInclusion wires f
  have hf : (∑ t, (f t) ^ 2) = 1 := by
    simp only [f, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  change (J.submatrix id k)ᴴ * J.submatrix id k = _
  rw [← Matrix.mul_one ((J.submatrix id k)ᴴ),
    cvqcPrivate2_compress_submatrix_columns, Matrix.mul_one, ticketWireInclusion_conjTranspose_mul_self wires f hf,
    Matrix.submatrix_one_embedding k]

private theorem cvqcPrivate2_ticketInclusion_compress_apply
    {α τ : Type*} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    (M : Matrix (α × τ) (α × τ) ℝ) (f : τ → ℝ) (i j : α) :
    ((ticketInclusion (α := α) f)ᴴ * M * ticketInclusion (α := α) f) i j =
      ∑ t, f t * ∑ u, M (i, t) (j, u) * f u := by
  have hEval (p : α × τ) : (M * ticketInclusion (α := α) f) p j = ∑ u, M p (j, u) * f u := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [ticketInclusion, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hEval]
  simp only [Matrix.conjTranspose_apply, star_trivial, ticketInclusion, Matrix.of_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem cvqcPrivate2_ticketInclusion_compress_submatrix
    {α β τ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype τ] [DecidableEq τ]
    (M : Matrix (β × τ) (β × τ) ℝ) (f : τ → ℝ) (k : α → β) :
    ((ticketInclusion (α := β) f)ᴴ * M * ticketInclusion (α := β) f).submatrix k k =
      (ticketInclusion (α := α) f)ᴴ * M.submatrix (Prod.map k id) (Prod.map k id) * ticketInclusion (α := α) f := by
  ext i j
  simp only [Matrix.submatrix_apply, cvqcPrivate2_ticketInclusion_compress_apply, Prod.map_apply, id_eq]

/-- Compress the selector after also restricting the spectators to a specified set of basis
states. The selector's block diagonal condition is only needed on those states. -/
theorem prepareSelectUnprepare_clean_block_average {b n : ℕ} (wires : Fin b ↪ Fin n)
    (select : List (RealInstr n)) {α : Type*} [Fintype α] [DecidableEq α]
    (k : α → TicketSpectators wires) (G : Qubits b → Matrix α α ℝ)
    (hSelect :
      let basis := fun p : α × Qubits b => (ticketWireBasisEquiv wires).symm (k p.1, p.2)
      (RealInstr.wordMatrix select).submatrix basis basis = Matrix.blockDiagonal G) :
    let J₀ := (ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)).submatrix id k
    J₀ᴴ * RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse) * J₀ =
      ∑ t, (1 / (2 : ℝ) ^ b) • G t := by
  let J₀ := ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)
  let S := RealInstr.wordMatrix select
  let e := ticketWireBasisEquiv wires
  let f := fun _ : Qubits b => ((Real.sqrt 2)⁻¹ : ℝ) ^ b
  let U := RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse)
  change (J₀.submatrix id k)ᴴ * U * (J₀.submatrix id k) = _
  have hCompress : (J₀ᴴ * U * J₀).submatrix k k =
      ((ticketInclusion (α := TicketSpectators wires) f)ᴴ * S.submatrix e.symm e.symm *
        ticketInclusion (α := TicketSpectators wires) f).submatrix k k :=
    congrArg (fun M => M.submatrix k k) (prepareSelectUnprepare_compress wires select)
  have hBlock : (S.submatrix e.symm e.symm).submatrix (Prod.map k id) (Prod.map k id) =
      Matrix.blockDiagonal G :=
    hSelect
  rw [cvqcPrivate2_compress_submatrix_columns, hCompress, cvqcPrivate2_ticketInclusion_compress_submatrix, hBlock,
    ticketInclusion_compress_blockDiagonal]
  simp only [f, ticketHadamardWord_amplitude_sq]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeParallelLookup


set_option autoImplicit false

namespace QSampVerif.NativeParallelLookup

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (Row width readRecord dataWire)

private def cvqcPrivate3_bitWords : (bits : ℕ) → List (Fin bits → Bool)
  | 0 => [Fin.elim0]
  | bits + 1 => (cvqcPrivate3_bitWords bits).map (Fin.cons false) ++ (cvqcPrivate3_bitWords bits).map (Fin.cons true)

private theorem cvqcPrivate3_bitWords_nodup (bits : ℕ) : (cvqcPrivate3_bitWords bits).Nodup := by
  induction bits with
  | zero => simp [cvqcPrivate3_bitWords]
  | succ bits ih =>
    have hCons (b : Bool) : Function.Injective (Fin.cons (α := fun _ : Fin (bits + 1) => Bool) b) := by
      intro v w h
      simpa using congrArg (fun f : Fin (bits + 1) → Bool => Fin.tail f) h
    simp only [cvqcPrivate3_bitWords, List.nodup_append]
    refine ⟨ih.map (hCons false), ih.map (hCons true), ?_⟩
    intro u hu v hv h
    obtain ⟨u', _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
    have he : false = true := by simpa using congrFun h 0
    contradiction

private theorem cvqcPrivate3_bitWords_mem {bits : ℕ} (w : Fin bits → Bool) : w ∈ cvqcPrivate3_bitWords bits := by
  induction bits with
  | zero =>
    have h : w = Fin.elim0 := funext fun i => i.elim0
    simp [cvqcPrivate3_bitWords, h]
  | succ bits ih =>
    have hTail := ih (Fin.tail w)
    simp only [cvqcPrivate3_bitWords, List.mem_append]
    cases hb : w 0
    · exact .inl (List.mem_map.mpr ⟨Fin.tail w, hTail, by simpa only [hb] using Fin.cons_self_tail w⟩)
    · exact .inr (List.mem_map.mpr ⟨Fin.tail w, hTail, by simpa only [hb] using Fin.cons_self_tail w⟩)

private theorem cvqcPrivate3_bitWords_length (bits : ℕ) : (cvqcPrivate3_bitWords bits).length = 2 ^ bits := by
  induction bits with
  | zero => rfl
  | succ bits ih => simp only [cvqcPrivate3_bitWords, List.length_append, List.length_map, ih, pow_succ, Nat.mul_two]

private theorem cvqcPrivate3_single_match {A B : Type} [DecidableEq A] (values : List A) (hNo : values.Nodup)
    (x : A) (hx : x ∈ values) (lookup : A → Bool) (b : B) :
    values.filterMap (fun y => if lookup y then if x = y then some b else none else none) =
      if lookup x then [b] else [] := by
  induction values with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.nodup_cons.mp hNo with ⟨hNotMem, hTail⟩
    by_cases he : x = y
    · subst y
      have hNone : ys.filterMap (fun y => if lookup y then if x = y then some b else none else none) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro y hy
        have hNe : x ≠ y := fun h => hNotMem (h.symm ▸ hy)
        cases lookup y <;> simp [hNe]
      cases eq : lookup x <;> simp [eq, hNone]
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left he
      rw [List.filterMap_cons, ih hTail hx']
      cases lookup y <;> simp [he]

private def cvqcPrivate3_row {n bits : ℕ} (i : Fin n) (s : Fin bits → Bool) : Row n n bits :=
  ⟨i, s, .x i⟩

private def cvqcPrivate3_activeRows {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) (i : Fin n) :
    List (Row n n bits) :=
  (cvqcPrivate3_bitWords bits).filterMap fun s => if f i s then some (cvqcPrivate3_row i s) else none

private def cvqcPrivate3_table {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    List (Row n n bits) :=
  (List.finRange n).flatMap (cvqcPrivate3_activeRows f)

private def cvqcPrivate3_selected {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) (program : Fin n → Fin bits → Bool) :
    List (Fin n) :=
  (List.finRange n).filter fun i => f i (program i)

private theorem cvqcPrivate3_activeRows_decode {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool)
    (program : Fin n → Fin bits → Bool) (i : Fin n) :
    NativeProgramInterpreter.decodedWord (cvqcPrivate3_activeRows f i) program =
      if f i (program i) then [Instr.x i] else [] := by
  unfold NativeProgramInterpreter.decodedWord cvqcPrivate3_activeRows
  rw [List.filterMap_filterMap]
  convert cvqcPrivate3_single_match (cvqcPrivate3_bitWords bits) (cvqcPrivate3_bitWords_nodup bits) (program i)
    (cvqcPrivate3_bitWords_mem (program i)) (f i) (Instr.x i) using 1
  apply List.filterMap_congr
  intro s _
  cases f i s <;> simp [cvqcPrivate3_row]

private theorem cvqcPrivate3_table_decode {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool)
    (program : Fin n → Fin bits → Bool) :
    NativeProgramInterpreter.decodedWord (cvqcPrivate3_table f) program = (cvqcPrivate3_selected f program).map Instr.x := by
  have hSplit (xs : List (Fin n)) :
      (xs.flatMap (fun i => if f i (program i) then [Instr.x i] else [])) =
        (xs.filter fun i => f i (program i)).map Instr.x := by
    induction xs with
    | nil => rfl
    | cons i xs ih => cases h : f i (program i) <;> simp [h, ih]
  unfold cvqcPrivate3_table cvqcPrivate3_selected
  change ((List.finRange n).flatMap (cvqcPrivate3_activeRows f)).filterMap _ = _
  rw [List.filterMap_flatMap, ← hSplit]
  exact List.flatMap_congr (fun i _ => cvqcPrivate3_activeRows_decode f program i)

private theorem cvqcPrivate3_x_eval {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.x i).apply ψ x = ψ (Function.update x i (! x i)) := by
  cases hi : x i <;> simp [Instr.apply, apply1, xMat, hi]

private theorem cvqcPrivate3_xWord_eval {n : ℕ} (targets : List (Fin n)) (hNo : targets.Nodup) (ψ : QState n)
    (x : Qubits n) :
    runLayer (targets.map Instr.x) ψ x = ψ (fun i => xor (x i) (decide (i ∈ targets))) := by
  induction targets generalizing ψ with
  | nil => simp [runLayer]
  | cons j js ih =>
    rcases List.nodup_cons.mp hNo with ⟨hNotMem, hTail⟩
    change runLayer (js.map Instr.x) ((Instr.x j).apply ψ) x = _
    rw [ih hTail, cvqcPrivate3_x_eval]
    congr 1
    funext i
    by_cases he : i = j
    · subst i
      cases x j <;> simp [hNotMem]
    · simp [List.mem_cons, he]

/-- Run a fixed Boolean lookup on each equally wide input slot and toggle one
output bit per slot. The lookup functions are fixed when constructing the circuit. -/
def circuit {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    Layered (width n n bits) :=
  NativeProgramInterpreter.circuit (cvqcPrivate3_table f)

/-- The fixed input patterns on which a Boolean lookup toggles its output. -/
def lookupCodes {bits : ℕ} (f : (Fin bits → Bool) → Bool) : List (Fin bits → Bool) :=
  (cvqcPrivate3_bitWords bits).filter f

/-- Decompose each parallel slot into relocations of one-slot templates. -/
theorem circuit_eq_templates {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    circuit f = (List.finRange n).flatMap (fun i =>
      (lookupCodes (f i)).flatMap (fun code =>
        Steane.embedCircuit (NativeProgramInterpreter.lookupRowEmbedding n bits i) (NativeProgramInterpreter.lookupRowTemplate code))) := by
  rw [circuit, NativeProgramInterpreter.circuit_eq_rows, cvqcPrivate3_table, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  have hActive : cvqcPrivate3_activeRows f i = (lookupCodes (f i)).map (cvqcPrivate3_row i) := by
    unfold cvqcPrivate3_activeRows lookupCodes
    induction cvqcPrivate3_bitWords bits with
    | nil => rfl
    | cons code codes ih => cases hf : f i code <;> simp [hf, ih]
  rw [hActive, List.flatMap_map]
  exact List.flatMap_congr (fun code _ => NativeProgramInterpreter.lookupRow_eq_template i code)

/-- Lookup is an exact reversible update on each basis fiber and also applies
to arbitrary complex superpositions of input records. -/
theorem run_circuit {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool)
    (ψ : QState (width n n bits))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := n) (slots := n) (bits := bits) x → ψ x = 0)
    (x : Qubits (width n n bits))
    (hx : ¬NativeProgramInterpreter.dirty (n := n) (slots := n) (bits := bits) x) :
    runLayered (circuit f) ψ x = ψ (Steane.replaceBits (dataWire n n bits) x
      (fun i => xor (x (dataWire n n bits i)) (f i (readRecord (n := n) x i)))) := by
  have hNo : (cvqcPrivate3_selected f (readRecord (n := n) x)).Nodup := (List.nodup_finRange n).filter _
  rw [circuit, NativeProgramInterpreter.run_circuit (cvqcPrivate3_table f) ψ hψ x hx, cvqcPrivate3_table_decode, cvqcPrivate3_xWord_eval _ hNo]
  simp [cvqcPrivate3_selected]

theorem circuit_clean {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool)
    (ψ : QState (width n n bits))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := n) (slots := n) (bits := bits) x → ψ x = 0)
    (x : Qubits (width n n bits))
    (hx : NativeProgramInterpreter.dirty (n := n) (slots := n) (bits := bits) x) :
    runLayered (circuit f) ψ x = 0 := NativeProgramInterpreter.circuit_clean _ ψ hψ x hx

theorem circuit_valid {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    ∀ l ∈ circuit f, LayerOk l := NativeProgramInterpreter.circuit_valid _

private theorem cvqcPrivate3_table_length_le {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    (cvqcPrivate3_table f).length ≤ n * 2 ^ bits := by
  have hLen (word : List (Fin n)) : (word.flatMap (cvqcPrivate3_activeRows f)).length ≤ word.length * 2 ^ bits := by
    induction word with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hHead : (cvqcPrivate3_activeRows f i).length ≤ 2 ^ bits :=
        (List.length_filterMap_le _ _).trans (cvqcPrivate3_bitWords_length bits).le
      omega
  simpa only [cvqcPrivate3_table, List.length_finRange] using hLen (List.finRange n)

/-- For fixed lookup arity, the actual native circuit uses linearly many gates
in the number of lookup operations. -/
theorem circuit_numInstr_le {n bits : ℕ} (f : Fin n → (Fin bits → Bool) → Bool) :
    numInstr (circuit f) ≤ n * 2 ^ bits * (2 * (2 + 35 * (126 * (bits + 1) + 92)) + 75) :=
  (NativeProgramInterpreter.circuit_numInstr_le (cvqcPrivate3_table f)).trans
    (Nat.mul_le_mul_right _ (cvqcPrivate3_table_length_le f))

end QSampVerif.NativeParallelLookup

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeWireGather


set_option autoImplicit false

namespace QSampVerif.NativeWireGather

open QAlgorithms QAlgorithms.Complexity

/-- Select a source for each destination in a disjoint register. Sources may
repeat. An absent source denotes the constant zero. -/
structure Layout (n inputs outputs : ℕ) where
  input : Fin inputs ↪ Fin n
  output : Fin outputs ↪ Fin n
  disjoint : ∀ i j, input i ≠ output j
  route : Fin outputs → Option (Fin inputs)

/-- The record written by a gather on zero-initialized destinations. -/
def gathered {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) (i : Fin outputs) : Bool :=
  ((L.route i).map (x ∘ L.input)).getD false

private noncomputable def cvqcPrivate4_gatherBasisFor {n inputs outputs : ℕ} (L : Layout n inputs outputs)
    (active : List (Fin outputs)) (x : Qubits n) : Qubits n :=
  Steane.replaceBits L.output x (fun i => xor (x (L.output i)) (if i ∈ active then gathered L x i else false))

/-- The reversible gather XORs the chosen source into each destination. -/
noncomputable def gatherBasis {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) : Qubits n :=
  cvqcPrivate4_gatherBasisFor L (List.finRange outputs) x

private theorem cvqcPrivate4_basisFor_input {n inputs outputs : ℕ} (L : Layout n inputs outputs) (active : List (Fin outputs))
    (x : Qubits n) (i : Fin inputs) : cvqcPrivate4_gatherBasisFor L active x (L.input i) = x (L.input i) :=
  Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => L.disjoint i j h.symm)

private theorem cvqcPrivate4_basisFor_outside {n inputs outputs : ℕ} (L : Layout n inputs outputs)
    (active : List (Fin outputs)) (x : Qubits n) (j : Fin n) (hj : ¬∃ i, L.output i = j) :
    cvqcPrivate4_gatherBasisFor L active x j = x j := Steane.replaceBits_outside _ _ _ _ hj

private theorem cvqcPrivate4_basisFor_output {n inputs outputs : ℕ} (L : Layout n inputs outputs)
    (active : List (Fin outputs)) (x : Qubits n) (i : Fin outputs) :
    cvqcPrivate4_gatherBasisFor L active x (L.output i) =
      xor (x (L.output i)) (if i ∈ active then gathered L x i else false) :=
  Steane.replaceBits_inside _ _ _ _

theorem gatherBasis_input {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) (i : Fin inputs) :
    gatherBasis L x (L.input i) = x (L.input i) := cvqcPrivate4_basisFor_input L _ x i

theorem gatherBasis_outside {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n)
    (j : Fin n) (hj : ¬∃ i, L.output i = j) : gatherBasis L x j = x j := cvqcPrivate4_basisFor_outside L _ x j hj

theorem gatherBasis_output {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) (i : Fin outputs) :
    gatherBasis L x (L.output i) = xor (x (L.output i)) (gathered L x i) := by
  simp only [gatherBasis, cvqcPrivate4_basisFor_output, List.mem_finRange, if_true]

theorem gathered_invariant {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n)
    (i : Fin outputs) : gathered L (gatherBasis L x) i = gathered L x i := by
  cases h : L.route i <;> simp [gathered, h, gatherBasis_input]

theorem gatherBasis_involution {n inputs outputs : ℕ} (L : Layout n inputs outputs) (x : Qubits n) :
    gatherBasis L (gatherBasis L x) = x := by
  funext j
  by_cases hj : ∃ i, L.output i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [gatherBasis_output, gathered_invariant, gatherBasis_output]
    cases x (L.output i) <;> cases gathered L x i <;> rfl
  · rw [gatherBasis_outside L _ j hj, gatherBasis_outside L _ j hj]

/-- Updating a disjoint register commutes with gathering. -/
theorem gatherBasis_replace {n inputs outputs k : ℕ} (L : Layout n inputs outputs) (e : Fin k ↪ Fin n)
    (hSrc : ∀ j i, e j ≠ L.input i) (hDst : ∀ j i, e j ≠ L.output i)
    (x : Qubits n) (y : Qubits k) :
    gatherBasis L (Steane.replaceBits e x y) = Steane.replaceBits e (gatherBasis L x) y := by
  funext w
  by_cases hw : ∃ j, e j = w
  · obtain ⟨j, rfl⟩ := hw
    rw [gatherBasis_outside L _ _ (fun ⟨i, hi⟩ => hDst j i hi.symm), Steane.replaceBits_inside,
      Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hw]
    by_cases ht : ∃ i, L.output i = w
    · obtain ⟨i, rfl⟩ := ht
      rw [gatherBasis_output, gatherBasis_output, Steane.replaceBits_outside _ _ _ _ hw]
      have hRead : (Steane.replaceBits e x y) ∘ L.input = x ∘ L.input := by
        funext j
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j', hj'⟩ => hSrc j' j hj')
      simp only [gathered, hRead]
    · rw [gatherBasis_outside L _ _ ht, gatherBasis_outside L _ _ ht,
        Steane.replaceBits_outside _ _ _ _ hw]


private def cvqcPrivate4_copyWord {n inputs outputs : ℕ} (L : Layout n inputs outputs) (active : List (Fin outputs)) :
    List (Instr n) :=
  active.filterMap (fun j => (L.route j).map (fun i => .cnot (L.input i) (L.output j) (L.disjoint i j)))

private theorem cvqcPrivate4_run_copyWord {n inputs outputs : ℕ} (L : Layout n inputs outputs) (active : List (Fin outputs))
    (hNo : active.Nodup) (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate4_copyWord L active) ψ x = ψ (cvqcPrivate4_gatherBasisFor L active x) := by
  induction active generalizing ψ with
  | nil =>
    rw [show runLayer (cvqcPrivate4_copyWord L []) ψ x = ψ x from rfl]
    apply congrArg ψ
    simpa [cvqcPrivate4_gatherBasisFor, Function.comp_def] using (Steane.replaceBits_restrict L.output x).symm
  | cons j js ih =>
    rcases List.nodup_cons.mp hNo with ⟨hj, hTail⟩
    cases hRoute : L.route j with
    | none =>
      simp only [cvqcPrivate4_copyWord, List.filterMap_cons, hRoute, Option.map_none]
      change runLayer (cvqcPrivate4_copyWord L js) ψ x = _
      rw [ih hTail]
      apply congrArg ψ
      funext w
      by_cases hw : ∃ k, L.output k = w
      · obtain ⟨k, rfl⟩ := hw
        by_cases h : k = j
        · subst k
          simp [cvqcPrivate4_basisFor_output, hj, gathered, hRoute]
        · simp [cvqcPrivate4_basisFor_output, h]
      · simp [cvqcPrivate4_basisFor_outside L _ x w hw]
    | some i =>
      simp only [cvqcPrivate4_copyWord, List.filterMap_cons, hRoute, Option.map_some]
      change runLayer (cvqcPrivate4_copyWord L js) ((Instr.cnot (L.input i) (L.output j) (L.disjoint i j)).apply ψ) x = _
      rw [ih hTail]
      simp only [Instr.apply, cnotState, cvqcPrivate4_basisFor_input]
      apply congrArg ψ
      funext w
      by_cases hw : ∃ k, L.output k = w
      · obtain ⟨k, rfl⟩ := hw
        by_cases h : k = j
        · subst k
          simp [cvqcPrivate4_basisFor_output, hj, gathered, hRoute]
        · rw [Function.update_of_ne (fun he => h (L.output.injective he))]
          simp [cvqcPrivate4_basisFor_output, h]
      · have hne : w ≠ L.output j := fun h => hw ⟨j, h.symm⟩
        simp [cvqcPrivate4_basisFor_outside L _ x w hw, hne]

/-- A wire gather uses at most one native CNOT per destination. -/
def circuit {n inputs outputs : ℕ} (L : Layout n inputs outputs) : Layered n :=
  singletonLayers [cvqcPrivate4_copyWord L (List.finRange outputs)]

/-- The two ordered wires of a CNOT template. -/
def pairEmbedding {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]⟩

def copyTemplate : Layered 2 := [[.cnot 0 1 (by decide)]]

theorem copyTemplate_embed {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    Steane.embedCircuit (pairEmbedding a b h) copyTemplate = [[.cnot a b h]] := rfl

/-- Each present gather route instantiates a fixed CNOT template. Missing
sources require no gates. -/
theorem circuit_eq_templates {n inputs outputs : ℕ} (L : Layout n inputs outputs) :
    circuit L = (List.finRange outputs).flatMap (fun j =>
      match L.route j with
      | none => []
      | some i => Steane.embedCircuit (pairEmbedding (L.input i) (L.output j) (L.disjoint i j)) copyTemplate) := by
  simp only [circuit, singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]
  induction (List.finRange outputs) with
  | nil => rfl
  | cons j js ih =>
    simp only [cvqcPrivate4_copyWord, copyTemplate_embed] at ih ⊢
    cases h : L.route j <;> simp [h, ih]

/-- Gather acts coherently on arbitrary complex amplitudes and is its own inverse. -/
theorem run_circuit {n inputs outputs : ℕ} (L : Layout n inputs outputs) (ψ : QState n) (x : Qubits n) :
    runLayered (circuit L) ψ x = ψ (gatherBasis L x) := by
  rw [circuit, singletonLayers_run]
  exact cvqcPrivate4_run_copyWord L _ (List.nodup_finRange _) ψ x

theorem circuit_valid {n inputs outputs : ℕ} (L : Layout n inputs outputs) :
    ∀ layer ∈ circuit L, LayerOk layer := singletonLayers_layerOk _

theorem circuit_numInstr_le {n inputs outputs : ℕ} (L : Layout n inputs outputs) : numInstr (circuit L) ≤ outputs := by
  rw [circuit, singletonLayers_numInstr]
  simpa only [cvqcPrivate4_copyWord, numInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.length_finRange] using List.length_filterMap_le _ (List.finRange outputs)

end QSampVerif.NativeWireGather

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealClifford


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Embed a complex state in real amplitudes with a phase wire and specified zero workspace. -/
def rebitWithWorkspace {n m : ℕ} (w : Fin n ↪ Fin m) (phase : Fin m) (blank : Finset (Fin m))
    (ψ : QState n) (x : Qubits m) : ℝ :=
  if ∀ j ∈ blank, x j = false then realifyState ψ (x ∘ w, x phase) else 0

private theorem cvqcPrivate5_restrict_wire_update {n m : ℕ} (w : Fin n ↪ Fin m) (i : Fin n)
    (x : Qubits m) (b : Bool) : Function.update x (w i) b ∘ w = Function.update (x ∘ w) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Function.update_of_ne (w.injective.ne h)]

private theorem cvqcPrivate5_rebitWithWorkspace_update_data {n m : ℕ} (w : Fin n ↪ Fin m) (phase : Fin m)
    (blank : Finset (Fin m)) (i : Fin n) (hPhase : w i ≠ phase) (hBlank : w i ∉ blank)
    (ψ : QState n) (x : Qubits m) (b : Bool) :
    rebitWithWorkspace w phase blank ψ (Function.update x (w i) b) =
      if ∀ j ∈ blank, x j = false then realifyState ψ (Function.update (x ∘ w) i b, x phase) else 0 := by
  have hClean : (∀ j ∈ blank, Function.update x (w i) b j = false) ↔ ∀ j ∈ blank, x j = false := by
    apply forall_congr'
    intro j
    by_cases hj : j ∈ blank
    · have hNe : j ≠ w i := fun h => hBlank (h ▸ hj)
      simp [hj, Function.update_of_ne hNe]
    · simp [hj]
  have hComp := cvqcPrivate5_restrict_wire_update w i x b
  simp only [rebitWithWorkspace, hClean, hComp, Function.update_of_ne hPhase.symm]

private theorem cvqcPrivate5_rebitWithWorkspace_update_phase {n m : ℕ} (w : Fin n ↪ Fin m) (phase : Fin m)
    (blank : Finset (Fin m)) (hWire : ∀ i, w i ≠ phase) (hBlank : phase ∉ blank)
    (ψ : QState n) (x : Qubits m) (b : Bool) :
    rebitWithWorkspace w phase blank ψ (Function.update x phase b) =
      if ∀ j ∈ blank, x j = false then realifyState ψ (x ∘ w, b) else 0 := by
  have hClean : (∀ j ∈ blank, Function.update x phase b j = false) ↔ ∀ j ∈ blank, x j = false := by
    apply forall_congr'
    intro j
    by_cases hj : j ∈ blank
    · have hNe : j ≠ phase := fun h => hBlank (h ▸ hj)
      simp [hj, Function.update_of_ne hNe]
    · simp [hj]
  have hComp : Function.update x phase b ∘ w = x ∘ w := by
    funext j
    exact Function.update_of_ne (hWire j) b x
  simp only [rebitWithWorkspace, hClean, hComp, Function.update_self]

/-- A target Hadamard becomes the same Hadamard on its real data wire. -/
theorem rebitWithWorkspace_h {n m : ℕ} (w : Fin n ↪ Fin m) (phase : Fin m)
    (blank : Finset (Fin m)) (i : Fin n) (hPhase : w i ≠ phase) (hBlank : w i ∉ blank)
    (ψ : QState n) :
    (RealInstr.h (w i)).apply (rebitWithWorkspace w phase blank ψ) =
      rebitWithWorkspace w phase blank ((Instr.h i).apply ψ) := by
  funext x
  simp only [RealInstr.apply, cvqcPrivate5_rebitWithWorkspace_update_data w phase blank i hPhase hBlank]
  rw [rebitWithWorkspace]
  by_cases h : ∀ j ∈ blank, x j = false
  · simp only [if_pos h]
    have hInv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have hPos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    change _ = realifyState (apply1 hMat i ψ) (x ∘ w, x phase)
    cases hData : x (w i) <;> cases x phase <;>
      simp [hData, realifyState, apply1, hMat, Complex.mul_re, Complex.mul_im, hInv, Function.comp_def]
    all_goals ring
  · simp [h]

/-- The exact real CNOT gadget implements the target CNOT, preserving the phase wire. -/
theorem rebitWithWorkspace_cnot {n m : ℕ} (w : Fin n ↪ Fin m) (phase spare : Fin m)
    (blank : Finset (Fin m)) (i j : Fin n) (hij : i ≠ j) (hPhase : w j ≠ phase)
    (hBlank : w j ∉ blank) (hi : w i ≠ spare) (hj : w j ≠ spare) (ψ : QState n) :
    RealInstr.evalWord (RealInstr.cxWord (w i) (w j) spare) (rebitWithWorkspace w phase blank ψ) =
      rebitWithWorkspace w phase blank ((Instr.cnot i j hij).apply ψ) := by
  rw [RealInstr.cxWord_apply _ _ _ (w.injective.ne hij) hi hj]
  funext x
  rw [cvqcPrivate5_rebitWithWorkspace_update_data w phase blank j hPhase hBlank, rebitWithWorkspace]
  rfl

/-- The exact real X gadget implements the target bit flip using the zero workspace. -/
theorem rebitWithWorkspace_x {n m : ℕ} (w : Fin n ↪ Fin m) (phase zero spare : Fin m)
    (blank : Finset (Fin m)) (i : Fin n) (hPhase : w i ≠ phase) (hBlank : w i ∉ blank)
    (hZero : zero ∈ blank) (hi : w i ≠ spare) (hza : zero ≠ spare) (ψ : QState n) :
    RealInstr.evalWord (RealInstr.xWord (w i) zero spare) (rebitWithWorkspace w phase blank ψ) =
      rebitWithWorkspace w phase blank ((Instr.x i).apply ψ) := by
  have hSupports (x : Qubits m) (hx : x zero = true) : rebitWithWorkspace w phase blank ψ x = 0 := by
    have hNo : ¬ ∀ j ∈ blank, x j = false :=
      fun h => (by decide : true ≠ false) (hx.symm.trans (h zero hZero))
    simp only [rebitWithWorkspace, if_neg hNo]
  have hIz : w i ≠ zero := fun h => hBlank (h ▸ hZero)
  rw [RealInstr.xWord_apply_clean _ _ _ hIz hi hza _ hSupports]
  funext x
  rw [cvqcPrivate5_rebitWithWorkspace_update_data w phase blank i hPhase hBlank, rebitWithWorkspace]
  congr 1
  cases hData : x (w i) <;>
    simp [Instr.apply, apply1, xMat, realifyState, hData]

private theorem cvqcPrivate5_apply_sMat_point {n : ℕ} (i : Fin n) (ψ : QState n) (x : Bits n) :
    apply1 sMat i ψ x = if x i then Complex.I * ψ x else ψ x := by
  unfold apply1
  rw [Finset.sum_eq_single (x i)]
  · simp [sMat, Function.update_eq_self]
  · intro b _ hb
    simp [sMat, Ne.symm hb]
  · simp

/-- Multiplying the complex amplitude by i becomes a controlled signed swap of the
phase wire. The data wire supplies the control of the S gate. -/
theorem rebitWithWorkspace_s {n m : ℕ} (w : Fin n ↪ Fin m) (phase spare : Fin m)
    (blank : Finset (Fin m)) (i : Fin n) (hWire : ∀ j, w j ≠ phase) (hBlank : phase ∉ blank)
    (hi : w i ≠ spare) (hp : phase ≠ spare) (ψ : QState n) :
    RealInstr.evalWord (RealInstr.czWord (w i) phase spare ++ RealInstr.cxWord (w i) phase spare)
      (rebitWithWorkspace w phase blank ψ) = rebitWithWorkspace w phase blank ((Instr.s i).apply ψ) := by
  simp only [RealInstr.evalWord_append, RealInstr.cxWord_apply _ _ _ (hWire i) hi hp,
    RealInstr.czWord_apply _ _ _ hi hp]
  funext x
  simp only [Function.update_self, Function.update_of_ne (hWire i),
    cvqcPrivate5_rebitWithWorkspace_update_phase w phase blank hWire hBlank]
  rw [rebitWithWorkspace]
  by_cases h : ∀ j ∈ blank, x j = false
  · simp only [if_pos h]
    change _ = realifyState (apply1 sMat i ψ) (x ∘ w, x phase)
    cases hData : x (w i) <;> cases x phase <;>
      simp [hData, cvqcPrivate5_apply_sMat_point, realifyState, Complex.mul_re, Complex.mul_im, Function.comp_def]
  · simp [h]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRoutedLookup


set_option autoImplicit false

namespace QSampVerif.NativeRoutedLookup

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire selectionWire zeroWire carryWire)
open NativeWireGather (gatherBasis gathered)

/-- Route immutable source bits to the record inputs of a fixed parallel lookup.
The gather destinations enumerate the lookup's records in slot order. -/
structure Layout (m inputs outputs bits : ℕ) where
  lookup : Fin (NativeProgramInterpreter.width outputs outputs bits) ↪ Fin m
  gather : NativeWireGather.Layout m inputs (outputs * bits)
  destination : ∀ (i : Fin outputs) (j : Fin bits),
    gather.output (finProdFinEquiv (i, j)) = lookup (recordWire outputs outputs bits i j)
  input_ne_data : ∀ j k, gather.input j ≠ lookup (NativeProgramInterpreter.dataWire outputs outputs bits k)

variable {m inputs outputs bits : ℕ}

/-- The destinations of the lookup's result bits in the ambient register. -/
def dataWire (L : Layout m inputs outputs bits) : Fin outputs ↪ Fin m :=
  (NativeProgramInterpreter.dataWire outputs outputs bits).trans L.lookup

private theorem cvqcPrivate6_recordBounds (i : Fin outputs) (j : Fin bits) :
    outputs ≤ (recordWire outputs outputs bits i j).val ∧
    (recordWire outputs outputs bits i j).val < outputs + outputs * bits := by
  have hi := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
  have hj := j.isLt
  rw [Nat.succ_mul] at hi
  change outputs ≤ outputs + i.val * bits + j.val ∧
    outputs + i.val * bits + j.val < outputs + outputs * bits
  omega

private theorem cvqcPrivate6_gather_ne_workspace (L : Layout m inputs outputs bits)
    (w : Fin (NativeProgramInterpreter.width outputs outputs bits)) (hw : outputs + outputs * bits ≤ w.val) :
    ¬∃ i, L.gather.output i = L.lookup w := by
  rintro ⟨i, hi⟩
  obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [L.destination] at hi
  have hEq := congrArg Fin.val (L.lookup.injective hi)
  have hLt := (cvqcPrivate6_recordBounds s j).2
  omega

private theorem cvqcPrivate6_dataFree (L : Layout m inputs outputs bits) (i : Fin outputs) (j : Fin (outputs * bits)) :
    dataWire L i ≠ L.gather.output j := by
  obtain ⟨⟨s, t⟩, rfl⟩ := finProdFinEquiv.surjective j
  intro he
  rw [L.destination] at he
  have h := congrArg Fin.val (L.lookup.injective he)
  change i.val = (recordWire outputs outputs bits s t).val at h
  have hi := i.isLt
  have hb := (cvqcPrivate6_recordBounds s t).1
  omega

/-- The lookup scratch is clean independently of the temporary input records. -/
def dirty (L : Layout m inputs outputs bits) (x : Qubits m) : Prop :=
  NativeProgramInterpreter.dirty (n := outputs) (slots := outputs) (bits := bits) (x ∘ L.lookup)

private theorem cvqcPrivate6_gather_preserves_dirty (L : Layout m inputs outputs bits) (x : Qubits m) :
    dirty L (gatherBasis L.gather x) ↔ dirty L x := by
  have hZero := NativeWireGather.gatherBasis_outside L.gather x
    (L.lookup (zeroWire outputs outputs bits))
    (cvqcPrivate6_gather_ne_workspace L _ (by change outputs + outputs * bits ≤ outputs + outputs * bits + bits + 3; omega))
  have hSelect := NativeWireGather.gatherBasis_outside L.gather x
    (L.lookup (selectionWire outputs outputs bits))
    (cvqcPrivate6_gather_ne_workspace L _ (by exact le_rfl))
  have hCarry (i : Fin (bits + 2)) := NativeWireGather.gatherBasis_outside L.gather x
    (L.lookup (carryWire outputs outputs bits i))
    (cvqcPrivate6_gather_ne_workspace L _ (by change outputs + outputs * bits ≤ outputs + outputs * bits + 1 + i.val; omega))
  simp only [dirty, NativeProgramInterpreter.dirty, Function.comp_apply, hZero, hSelect, hCarry]

private theorem cvqcPrivate6_restrict_replace {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n) :
    Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside e x y)

private theorem cvqcPrivate6_replace_nested {k n m : ℕ} (e : Fin k ↪ Fin n) (f : Fin n ↪ Fin m) (x : Qubits m)
    (y : Qubits k) :
    Steane.replaceBits f x (Steane.replaceBits e (x ∘ f) y) = Steane.replaceBits (e.trans f) x y := by
  funext j
  by_cases h₁ : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h₁
    rw [Steane.replaceBits_inside]
    by_cases h₂ : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := h₂
      exact (Steane.replaceBits_inside _ _ _ a).trans (Steane.replaceBits_inside (e.trans f) x y a).symm
    · have h₃ : ¬∃ a, (e.trans f) a = f i := fun ⟨a, ha⟩ => h₂ ⟨a, f.injective ha⟩
      rw [Steane.replaceBits_outside _ _ _ _ h₂, Steane.replaceBits_outside _ _ _ _ h₃]
      rfl
  · have h₂ : ¬∃ a, (e.trans f) a = j := fun ⟨a, ha⟩ => h₁ ⟨e a, ha⟩
    rw [Steane.replaceBits_outside _ _ _ _ h₁, Steane.replaceBits_outside _ _ _ _ h₂]

/-- The lookup sees the original record XOR the gathered sources. For an
initialized record this is exactly the selected source bit or the constant zero. -/
def record (L : Layout m inputs outputs bits) (x : Qubits m) (i : Fin outputs) (j : Fin bits) : Bool :=
  xor (x (L.lookup (recordWire outputs outputs bits i j))) (gathered L.gather x (finProdFinEquiv (i, j)))

private theorem cvqcPrivate6_record_eq (L : Layout m inputs outputs bits) (x : Qubits m) (i : Fin outputs) :
    NativeProgramInterpreter.readRecord (n := outputs) (gatherBasis L.gather x ∘ L.lookup) i = record L x i := by
  funext j
  change gatherBasis L.gather x (L.lookup (recordWire outputs outputs bits i j)) = _
  rw [← L.destination, NativeWireGather.gatherBasis_output]
  unfold record
  rw [L.destination]

/-- Populate the lookup records, toggle the output bits, and erase the temporary
record changes by replaying the original gather. -/
def circuit (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool) : Layered m :=
  NativeWireGather.circuit L.gather ++ Steane.embedCircuit L.lookup (NativeParallelLookup.circuit f) ++
    NativeWireGather.circuit L.gather

private theorem cvqcPrivate6_run_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private theorem cvqcPrivate6_run_embedded (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (ψ : QState m) (hψ : ∀ x, dirty L x → ψ x = 0) (x : Qubits m) (hx : ¬dirty L x) :
    runLayered (Steane.embedCircuit L.lookup (NativeParallelLookup.circuit f)) ψ x =
      ψ (Steane.replaceBits (dataWire L) x (fun i => xor (x (dataWire L i))
        (f i (NativeProgramInterpreter.readRecord (n := outputs) (x ∘ L.lookup) i)))) := by
  rw [Steane.runEmbedded_apply]
  have hFiber (y : Qubits (NativeProgramInterpreter.width outputs outputs bits))
      (hy : NativeProgramInterpreter.dirty (n := outputs) (slots := outputs) (bits := bits) y) :
      ψ (Steane.replaceBits L.lookup x y) = 0 :=
    hψ _ (by simpa only [dirty, cvqcPrivate6_restrict_replace] using hy)
  rw [NativeParallelLookup.run_circuit f _ hFiber _ hx]
  simp only [cvqcPrivate6_replace_nested]
  rfl

/-- The routed lookup applies the requested Boolean updates, leaving the source
register, program records and scratch unchanged. It acts coherently on all fibers. -/
theorem run_circuit (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (ψ : QState m) (hψ : ∀ x, dirty L x → ψ x = 0) (x : Qubits m) (hx : ¬dirty L x) :
    runLayered (circuit L f) ψ x =
      ψ (Steane.replaceBits (dataWire L) x
        (fun i => xor (x (dataWire L i)) (f i (record L x i)))) := by
  let before := runLayered (NativeWireGather.circuit L.gather) ψ
  have hBefore : ∀ y, dirty L y → before y = 0 := by
    intro y hy
    exact (NativeWireGather.run_circuit _ _ _).trans (hψ _ ((cvqcPrivate6_gather_preserves_dirty L y).mpr hy))
  have hx' : ¬dirty L (gatherBasis L.gather x) := fun h => hx ((cvqcPrivate6_gather_preserves_dirty L x).mp h)
  rw [circuit, cvqcPrivate6_run_append, cvqcPrivate6_run_append, NativeWireGather.run_circuit]
  change runLayered (Steane.embedCircuit L.lookup (NativeParallelLookup.circuit f)) before
    (gatherBasis L.gather x) = _
  rw [cvqcPrivate6_run_embedded L f before hBefore _ hx']
  have hd (i : Fin outputs) : gatherBasis L.gather x (dataWire L i) = x (dataWire L i) :=
    NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨j, h⟩ => cvqcPrivate6_dataFree L i j h.symm)
  rw [show ∀ y, before y = ψ (gatherBasis L.gather y) from NativeWireGather.run_circuit _ _,
    NativeWireGather.gatherBasis_replace L.gather (dataWire L)
      (fun i j => (L.input_ne_data j i).symm) (cvqcPrivate6_dataFree L),
    NativeWireGather.gatherBasis_involution]
  simp only [hd, cvqcPrivate6_record_eq]

theorem circuit_clean (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (ψ : QState m) (hψ : ∀ x, dirty L x → ψ x = 0) (x : Qubits m) (hx : dirty L x) :
    runLayered (circuit L f) ψ x = 0 := by
  let before := runLayered (NativeWireGather.circuit L.gather) ψ
  have hFiber (y : Qubits (NativeProgramInterpreter.width outputs outputs bits))
      (hy : NativeProgramInterpreter.dirty (n := outputs) (slots := outputs) (bits := bits) y) :
      before (Steane.replaceBits L.lookup (gatherBasis L.gather x) y) = 0 := by
    rw [show ∀ z, before z = ψ (gatherBasis L.gather z) from NativeWireGather.run_circuit _ _]
    exact hψ _ ((cvqcPrivate6_gather_preserves_dirty L _).mpr (by simpa only [dirty, cvqcPrivate6_restrict_replace] using hy))
  have hx' : dirty L (gatherBasis L.gather x) := (cvqcPrivate6_gather_preserves_dirty L x).mpr hx
  rw [circuit, cvqcPrivate6_run_append, cvqcPrivate6_run_append, NativeWireGather.run_circuit, Steane.runEmbedded_apply]
  exact NativeParallelLookup.circuit_clean f _ hFiber _ hx'

private theorem cvqcPrivate6_numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

theorem embedCircuit_numInstr {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    numInstr (Steane.embedCircuit e c) = numInstr c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change (l.map (Steane.embedInstr e)).length + numInstr (Steane.embedCircuit e ls) = l.length + numInstr ls
    rw [List.length_map, ih]

/-- Routing contributes at most two CNOTs per input record bit. -/
theorem circuit_numInstr_le (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool) :
    numInstr (circuit L f) ≤ 2 * (outputs * bits) +
      outputs * 2 ^ bits * (2 * (2 + 35 * (126 * (bits + 1) + 92)) + 75) := by
  simp only [circuit, cvqcPrivate6_numInstr_append, embedCircuit_numInstr]
  have h₁ := NativeWireGather.circuit_numInstr_le L.gather
  have h₂ := NativeParallelLookup.circuit_numInstr_le f
  omega

private theorem cvqcPrivate6_records_injective (outputs bits : ℕ) :
    Function.Injective (fun i : Fin outputs × Fin bits => recordWire outputs outputs bits i.1 i.2) := by
  intro i j h
  apply finProdFinEquiv.injective
  apply Fin.ext
  have he := congrArg Fin.val h
  change outputs + i.1.val * bits + i.2.val = outputs + j.1.val * bits + j.2.val at he
  change i.2.val + bits * i.1.val = j.2.val + bits * j.1.val
  simpa only [Nat.mul_comm bits, Nat.add_comm] using
    (Nat.add_left_cancel (show outputs + (i.1.val * bits + i.2.val) =
      outputs + (j.1.val * bits + j.2.val) by simpa only [Nat.add_assoc] using he))

/-- A concrete layout with the input bank first, then the result register,
temporary records, and the reusable lookup scratch. -/
def onBanks (route : Fin outputs → Fin bits → Option (Fin inputs)) :
    Layout (inputs + NativeProgramInterpreter.width outputs outputs bits) inputs outputs bits where
  lookup := Fin.natAddEmb inputs
  gather := {
    input := Fin.castAddEmb _
    output := ⟨fun j => let i := finProdFinEquiv.symm j
                  (Fin.natAddEmb inputs) (recordWire outputs outputs bits i.1 i.2),
      (Fin.natAddEmb inputs).injective.comp ((cvqcPrivate6_records_injective outputs bits).comp finProdFinEquiv.symm.injective)⟩
    disjoint := by
      intro j k h
      have he := congrArg Fin.val h
      change j.val = inputs + (recordWire outputs outputs bits _ _).val at he
      have hn := j.isLt
      omega
    route := fun j => let i := finProdFinEquiv.symm j; route i.1 i.2 }
  destination := by
    intro i j
    change (Fin.natAddEmb inputs)
      (recordWire outputs outputs bits (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = _
    rw [Equiv.symm_apply_apply]
  input_ne_data := by
    intro j k h
    have he := congrArg Fin.val h
    change j.val = inputs + k.val at he
    have hn := j.isLt
    omega

/-- With the temporary records initialized to zero, every lookup slot reads the
indicated wires of the original input bank. -/
theorem onBanks_record (route : Fin outputs → Fin bits → Option (Fin inputs))
    (x : Qubits (inputs + NativeProgramInterpreter.width outputs outputs bits))
    (hZero : ∀ i j, x ((onBanks route).lookup (recordWire outputs outputs bits i j)) = false)
    (i : Fin outputs) (j : Fin bits) :
    record (onBanks route) x i j = ((route i j).map (x ∘ (Fin.castAddEmb _))).getD false := by
  rw [record, hZero, Bool.false_xor]
  change ((route (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).map (x ∘ (Fin.castAddEmb _))).getD false = _
  rw [Equiv.symm_apply_apply]

private theorem cvqcPrivate6_support_embed {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n) :
    (Steane.embedInstr e g).support = g.support.map e := by
  cases g <;> simp [Steane.embedInstr, Instr.support]

theorem embedCircuit_valid {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (h : ∀ l ∈ c, LayerOk l) : ∀ l ∈ Steane.embedCircuit e c, LayerOk l := by
  intro l hl
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
  rw [LayerOk, List.pairwise_map]
  apply (h s hs).imp
  intro a b hab
  simpa only [cvqcPrivate6_support_embed, Finset.disjoint_map] using hab

theorem circuit_valid (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool) :
    ∀ l ∈ circuit L f, LayerOk l := by
  intro l hl
  simp only [circuit, List.mem_append] at hl
  rcases hl with (h | h) | h
  · exact NativeWireGather.circuit_valid _ _ h
  · exact embedCircuit_valid _ _ (NativeParallelLookup.circuit_valid f) _ h
  · exact NativeWireGather.circuit_valid _ _ h

end QSampVerif.NativeRoutedLookup

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealTBlockEncoding


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Signed permutations used in the half-scale block encoding of the realified T gate.
The first bit is the data bit and the second is the shared phase bit. -/
def realTSelectMatrix : Fin 4 → Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  ![1,
    Matrix.diagonal (fun x => if x.1 then -1 else 1),
    Matrix.of (fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then if y.2 then -1 else 1 else 0),
    Matrix.of (fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then if x.1 = y.2 then -1 else 1 else 0)]

private theorem cvqcPrivate7_inverseSqrtTwo_eq_sqrt_div :
    DyadicTickets.inverseSqrtTwo = Real.sqrt 2 / 2 := by
  unfold DyadicTickets.inverseSqrtTwo
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Realifying T at half amplitude gives the four positive multiples of signed permutations. -/
theorem half_realify_tMat :
    (1 / 2 : ℝ) • realifyMatrix tMat = ∑ i, DyadicTickets.coefficients i • realTSelectMatrix i := by
  have hExp : Complex.exp (Complex.I * Real.pi / 4) =
      (Real.sqrt 2 / 2 : ℝ) + Complex.I * (Real.sqrt 2 / 2 : ℝ) := by
    rw [show Complex.I * Real.pi / 4 = (Real.pi / 4 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  ext ⟨a,b⟩ ⟨a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [Fin.sum_univ_four, DyadicTickets.coefficients, cvqcPrivate7_inverseSqrtTwo_eq_sqrt_div, realTSelectMatrix, realifyMatrix,
      tMat, hExp, Complex.mul_re, Complex.mul_im] <;> ring

theorem realTSelectMatrix_orthogonal (i : Fin 4) :
    (realTSelectMatrix i)ᴴ * realTSelectMatrix i = 1 := by
  fin_cases i <;> ext ⟨a,b⟩ ⟨a',b'⟩ <;>
    cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [realTSelectMatrix, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Fintype.sum_prod_type]


open scoped Matrix.Norms.L2Operator

private theorem cvqcPrivate7_norm_realTSelectMatrix_le_one (i : Fin 4) : ‖realTSelectMatrix i‖ ≤ 1 := by
  have hOne : ‖(1 : Matrix (Bool × Bool) (Bool × Bool) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hSq := Matrix.l2_opNorm_conjTranspose_mul_self (realTSelectMatrix i)
  rw [realTSelectMatrix_orthogonal] at hSq
  nlinarith [norm_nonneg (realTSelectMatrix i)]

/-- The selector branches with cancelling identity and negative-identity fillers. -/
def realTTicketMatrix : Fin 6 → Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  ![realTSelectMatrix 0, realTSelectMatrix 1, realTSelectMatrix 2, realTSelectMatrix 3, 1, -1]

theorem realTTicketMatrix_orthogonal (i : Fin 6) :
    (realTTicketMatrix i)ᴴ * realTTicketMatrix i = 1 := by
  have h (j : Fin 4) : (realTSelectMatrix j)ᵀ * realTSelectMatrix j = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using realTSelectMatrix_orthogonal j
  fin_cases i <;> simp [realTTicketMatrix, h]

/-- The uniform ticket average is within the rounding error of the half-scale T block. -/
theorem norm_realTTicket_average_error (bits : ℕ) (hbits : 1 ≤ bits) :
    ‖(∑ t : Qubits bits, (1 / (2 : ℝ) ^ bits) •
        realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))) -
      (1 / 2 : ℝ) • realifyMatrix tMat‖ ≤ 8 / (2 : ℝ) ^ bits := by
  let scale : ℝ := 1 / (2 : ℝ) ^ bits
  have hActive (i : Fin 4) : realTTicketMatrix (i.castAdd 2) = realTSelectMatrix i := by
    fin_cases i <;> rfl
  have hAvg :
      (∑ t : Qubits bits, scale •
        realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))) =
        ∑ i : Fin 4, ((DyadicTickets.sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits) •
          realTSelectMatrix i := by
    change (∑ t : Qubits bits, scale • realTTicketMatrix (DyadicTickets.interval bits hbits (ticketOfBits bits t))) = _
    rw [DyadicTickets.sum_interval_bits bits hbits (fun i => scale • realTTicketMatrix i), Fin.sum_univ_add (a := 4) (b := 2), Fin.sum_univ_two]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hActive, DyadicTickets.sizes_filler]
    have h₀ : realTTicketMatrix ((0 : Fin 2).natAdd 4) = 1 := rfl
    have h₁ : realTTicketMatrix ((1 : Fin 2).natAdd 4) = -1 := rfl
    simp only [h₀, h₁, smul_neg, add_neg_cancel, add_zero, scale, div_eq_mul_inv, one_mul]
  rw [show (1 / (2 : ℝ) ^ bits) = scale from rfl, hAvg, half_realify_tMat, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 4, |(DyadicTickets.sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits -
        DyadicTickets.coefficients i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (cvqcPrivate7_norm_realTSelectMatrix_le_one i)
    _ ≤ _ := (DyadicTickets.activeWeight_totalError bits hbits).le

theorem realify_tMat_orthogonal : (realifyMatrix tMat)ᴴ * realifyMatrix tMat = 1 := by
  let z := Complex.exp (Complex.I * Real.pi / 4)
  have hzNorm : ‖z‖ = 1 := by
    change ‖Complex.exp (Complex.I * Real.pi / 4)‖ = _
    rw [show Complex.I * Real.pi / 4 = (Real.pi / 4 : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hz : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hzNorm]
    norm_num
  have hT : tMatᴴ * tMat = 1 := by
    ext a b
    cases a <;> cases b <;> simp [tMat, Matrix.mul_apply]
    exact hz
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact realifyMatrix_orthogonal tMat hT

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealTicketSelector


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms ReversibleBitGate

/-- The six operations selected by the four dyadic intervals and their two cancelling fillers.
The Z on the flag supplies the sign of the negated operations. -/
def realTicketBranchWord {n : ℕ} (flag data phase zero spare : Fin n) (i : Fin 6) : List (RealInstr n) :=
  ![[], RealInstr.czWord flag data spare,
    RealInstr.czWord flag phase spare ++ RealInstr.cxWord flag phase spare,
    RealInstr.zWord flag zero spare ++ RealInstr.czWord flag data spare ++
      RealInstr.czWord flag phase spare ++ RealInstr.cxWord flag phase spare,
    [], RealInstr.zWord flag zero spare] i

/-- The sign at an output basis vector of the chosen branch. -/
def realTicketBranchSign (i : Fin 6) (selected data phase : Bool) : ℝ :=
  if selected && (![false, data, !phase, xor data phase, false, true] i) then -1 else 1

/-- The phase bit of the input associated with an output basis vector of a branch. -/
def realTicketBranchBit (i : Fin 6) (selected phase : Bool) : Bool :=
  xor phase (selected && (i == 2 || i == 3))

theorem eval_realTicketBranchWord {n : ℕ} (flag data phase zero spare : Fin n)
    (hfp : flag ≠ phase) (hfz : flag ≠ zero) (hfa : flag ≠ spare)
    (hdp : data ≠ phase) (hpz : phase ≠ zero) (hda : data ≠ spare) (hpa : phase ≠ spare) (hza : zero ≠ spare)
    (i : Fin 6) (φ : Qubits n → ℝ) (x : Qubits n) (hx : x zero = false) :
    RealInstr.evalWord (realTicketBranchWord flag data phase zero spare i) φ x =
      realTicketBranchSign i (x flag) (x data) (x phase) *
        φ (Function.update x phase (realTicketBranchBit i (x flag) (x phase))) := by
  have hSame (b : Bool) (hb : x phase = b) : Function.update x phase b = x := by
    rw [← hb, Function.update_eq_self]
  fin_cases i <;> simp [realTicketBranchWord, realTicketBranchSign, realTicketBranchBit]
  all_goals
    simp only [RealInstr.evalWord_append,
      RealInstr.czWord_apply flag data spare hfa hda, RealInstr.czWord_apply flag phase spare hfa hpa,
      RealInstr.cxWord_apply flag phase spare hfp hfa hpa,
      RealInstr.zWord_apply flag zero spare hfz hfa hza,
      Function.update_self, Function.update_of_ne hfp, Function.update_of_ne hdp,
      Function.update_of_ne hpz.symm]
  all_goals
    cases hF : x flag <;> cases hD : x data <;> cases hP : x phase <;>
      simp [hx, hSame _ hP]

private theorem cvqcPrivate8_realTicketBranchWord_distinct {n : ℕ} (flag data phase zero spare : Fin n)
    (hfd : flag ≠ data) (hfp : flag ≠ phase) (hfz : flag ≠ zero) (hfa : flag ≠ spare)
    (hda : data ≠ spare) (hpa : phase ≠ spare) (hza : zero ≠ spare) (i : Fin 6) :
    ∀ q ∈ realTicketBranchWord flag data phase zero spare i, q.DistinctWires := by
  intro q hq
  have hData := RealInstr.czWord_distinct flag data spare hfd hfa hda q
  have hPhaseZ := RealInstr.czWord_distinct flag phase spare hfp hfa hpa q
  have hPhaseX := RealInstr.cxWord_distinct flag phase spare hfp hfa hpa q
  have hSign := RealInstr.zWord_distinct flag zero spare hfz hfa hza q
  fin_cases i <;> simp [realTicketBranchWord] at hq <;> tauto

/-- Compute the interval predicate, apply the corresponding signed permutation, and
erase the comparator workspace. -/
def realTicketControlledWord {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (data phase zero spare : Fin n) (i : Fin 6) : List (RealInstr n) :=
  let g := intervalFlagGates (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)
  let flag := w ⟨3 * (bits + 1) + 2, by omega⟩
  compileReal w zero spare g ++ realTicketBranchWord flag data phase zero spare i ++
    compileReal w zero spare g.reverse

private theorem cvqcPrivate8_realTicketControlledWord_distinct {n : ℕ} (bits : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (data phase zero spare : Fin n)
    (hd : ∀ j, w j ≠ data) (hp : ∀ j, w j ≠ phase) (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare)
    (hda : data ≠ spare) (hpa : phase ≠ spare) (hza : zero ≠ spare) (i : Fin 6) :
    ∀ q ∈ realTicketControlledWord bits w data phase zero spare i, q.DistinctWires := by
  let lower := DyadicTickets.lowerBits bits i
  let upper := DyadicTickets.upperBits bits i
  let g := intervalFlagGates (bits + 1) lower upper
  let f : Fin (3 * (bits + 1) + 3) := ⟨3 * (bits + 1) + 2, by omega⟩
  have hLower : lower.length ≤ bits + 1 := (DyadicTickets.lowerBits_length bits i).le
  have hUpper : upper.length ≤ bits + 1 := (DyadicTickets.upperBits_length bits i).le
  have hValid : ∀ k ∈ g, k.Valid := intervalFlagGates_valid _ _ _ hLower hUpper
  have hRange : ∀ k ∈ g, ∀ j ∈ k.wires, j < 3 * (bits + 1) + 3 := by
    intro k hk j hj
    exact (intervalFlagGates_wires _ _ _ hLower hUpper k hk j hj).trans_lt (by omega)
  intro q hq
  change q ∈ compileReal w zero spare g ++ realTicketBranchWord (w f) data phase zero spare i ++
    compileReal w zero spare g.reverse at hq
  simp only [List.mem_append] at hq
  rcases hq with (h | h) | h
  · exact compileReal_distinct w zero spare hz ha hza g hRange hValid q h
  · exact cvqcPrivate8_realTicketBranchWord_distinct (w f) data phase zero spare (hd f) (hp f) (hz f) (ha f)
      hda hpa hza i q h
  · exact compileReal_distinct w zero spare hz ha hza g.reverse
      (fun k hk => hRange k (List.mem_reverse.mp hk))
      (fun k hk => hValid k (List.mem_reverse.mp hk)) q h

/-- Every branch uses linear size, including computation and uncomputation of the interval. -/
theorem realTicketControlledWord_length {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (data phase zero spare : Fin n) (i : Fin 6) :
    (realTicketControlledWord bits w data phase zero spare i).length ≤ 480 * (bits + 1) + 240 := by
  let g := intervalFlagGates (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)
  let f : Fin (3 * (bits + 1) + 3) := ⟨3 * (bits + 1) + 2, by omega⟩
  change (compileReal w zero spare g ++ realTicketBranchWord (w f) data phase zero spare i ++
    compileReal w zero spare g.reverse).length ≤ _
  have hBranch : (realTicketBranchWord (w f) data phase zero spare i).length ≤ 60 := by
    fin_cases i <;> norm_num [realTicketBranchWord]
  have hInterval : g.length ≤ 8 * (bits + 1) + 3 := by
    have h := intervalFlagGates_length (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)
    rw [DyadicTickets.lowerBits_length, DyadicTickets.upperBits_length] at h
    change g.length ≤ _ at h
    omega
  have hForward := compileReal_length w zero spare g
  have hBackward := compileReal_length w zero spare g.reverse
  simp only [List.length_append, List.length_reverse] at hBackward ⊢
  omega

/-- Exact signed permutation on basis assignments with clean comparison scratch.
The ticket and auxiliary wires are preserved on either branch. -/
theorem eval_realTicketControlledWord {n : ℕ} (bits : ℕ) (hbits : 1 ≤ bits)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (data phase zero spare : Fin n)
    (hd : ∀ j, w j ≠ data) (hp : ∀ j, w j ≠ phase) (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare)
    (hdp : data ≠ phase) (hpz : phase ≠ zero) (hda : data ≠ spare) (hpa : phase ≠ spare)
    (hza : zero ≠ spare) (i : Fin 6) (ψ : Qubits n → ℝ) (x : Qubits n)
    (hx : x zero = false) (hClean : ∀ j, bits ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    let on := decide (DyadicTickets.inInterval bits i (ticketNumber (restrictBasis w x) 0 bits))
    RealInstr.evalWord (realTicketControlledWord bits w data phase zero spare i) ψ x =
      realTicketBranchSign i on (x data) (x phase) *
        ψ (Function.update x phase (realTicketBranchBit i on (x phase))) := by
  let width := bits + 1
  let lower := DyadicTickets.lowerBits bits i
  let upper := DyadicTickets.upperBits bits i
  let gates := intervalFlagGates width lower upper
  let f : Fin (3 * width + 3) := ⟨3 * width + 2, by omega⟩
  let y := runPlaced w zero gates x
  have hLower : lower.length = width := DyadicTickets.lowerBits_length bits i
  have hUpper : upper.length = width := DyadicTickets.upperBits_length bits i
  have hValid : ∀ g ∈ gates, g.Valid := intervalFlagGates_valid _ _ _ hLower.le hUpper.le
  have hRange (g : ReversibleBitGate) (hg : g ∈ gates) (j : ℕ) (hj : j ∈ g.wires) : j < 3 * width + 3 :=
    (intervalFlagGates_wires _ _ _ hLower.le hUpper.le g hg j hj).trans_lt (by omega)
  have hF : y (w f) = decide (DyadicTickets.inInterval bits i (ticketNumber (restrictBasis w x) 0 bits)) := by
    have hRestrict := congrFun (runPlaced_restrict w zero gates hRange x) (3 * width + 2)
    change restrictBasis w y (3 * width + 2) = _
      at hRestrict
    rw [restrictBasis, dif_pos (by omega)] at hRestrict
    refine hRestrict.trans (DyadicTickets.intervalFlagGates_ticket_result bits hbits i (restrictBasis w x) ?_ ?_)
    · exact hClean bits le_rfl (by omega)
    · intro j hj₁ hj₂
      exact hClean j (by omega) hj₂
  have hD : y data = x data := runPlaced_outside w zero data hd gates hRange x
  have hP : y phase = x phase := runPlaced_outside w zero phase hp gates hRange x
  have h :=
    compileReal_act_uncompute w zero spare phase hz ha hza hp hpz gates hRange hValid
      (realTicketBranchWord (w f) data phase zero spare i)
      (fun q => realTicketBranchSign i (q (w f)) (q data) (q phase))
      (fun q => realTicketBranchBit i (q (w f)) (q phase))
      (eval_realTicketBranchWord (w f) data phase zero spare (hp f) (hz f) (ha f) hdp hpz hda hpa hza i)
      ψ x hx
  change RealInstr.evalWord (realTicketControlledWord bits w data phase zero spare i) ψ x =
    realTicketBranchSign i _ _ _ * ψ (Function.update x phase (realTicketBranchBit i _ _))
  change _ = realTicketBranchSign i (y (w f)) (y data) (y phase) *
    ψ (Function.update x phase (realTicketBranchBit i (y (w f)) (y phase))) at h
  unfold realTicketControlledWord
  simpa only [hF, hD, hP] using h

private theorem cvqcPrivate8_restrictBasis_update_external {m n : ℕ} (w : Fin m ↪ Fin n) (phase : Fin n)
    (h : ∀ i, w i ≠ phase) (x : Qubits n) (p : Bool) :
    restrictBasis w (Function.update x phase p) = restrictBasis w x := by
  funext j
  by_cases hj : j < m
  · simp [restrictBasis, hj, Function.update_of_ne (h ⟨j, hj⟩)]
  · simp [restrictBasis, hj]

/-- Execute the six branch words. On any ticket exactly one branch is active. -/
def realTicketSelectorWord {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (data phase zero spare : Fin n) : List (RealInstr n) :=
  (List.ofFn fun i : Fin 6 => realTicketControlledWord bits w data phase zero spare i).flatten

/-- Every CCZ in the ticket selector acts on three distinct wires. -/
theorem realTicketSelectorWord_distinct {n : ℕ} (bits : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (data phase zero spare : Fin n)
    (hd : ∀ j, w j ≠ data) (hp : ∀ j, w j ≠ phase) (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare)
    (hda : data ≠ spare) (hpa : phase ≠ spare) (hza : zero ≠ spare) :
    ∀ q ∈ realTicketSelectorWord bits w data phase zero spare, q.DistinctWires := by
  intro q hq
  obtain ⟨branch, hb, hq⟩ := List.mem_flatten.mp hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact cvqcPrivate8_realTicketControlledWord_distinct bits w data phase zero spare hd hp hz ha hda hpa hza i q hq

theorem realTicketSelectorWord_length {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (data phase zero spare : Fin n) :
    (realTicketSelectorWord bits w data phase zero spare).length ≤ 2880 * (bits + 1) + 1440 := by
  simp only [realTicketSelectorWord, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin 6, (480 * (bits + 1) + 240) :=
      Finset.sum_le_sum fun i _ => realTicketControlledWord_length bits w data phase zero spare i
    _ = _ := by simp; omega

/-- The H/CCZ selector acts according to the unique dyadic ticket interval while retaining the
ticket and erasing the comparison scratch. -/
theorem eval_realTicketSelectorWord {n : ℕ} (bits : ℕ) (hbits : 1 ≤ bits)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (data phase zero spare : Fin n)
    (hd : ∀ j, w j ≠ data) (hp : ∀ j, w j ≠ phase) (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare)
    (hdp : data ≠ phase) (hpz : phase ≠ zero) (hda : data ≠ spare) (hpa : phase ≠ spare)
    (hza : zero ≠ spare) (ψ : Qubits n → ℝ) (x : Qubits n)
    (hx : x zero = false) (hClean : ∀ j, bits ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    let ticket := ticketOfBits bits (fun i => restrictBasis w x i.val)
    let selected := DyadicTickets.interval bits hbits ticket
    RealInstr.evalWord (realTicketSelectorWord bits w data phase zero spare) ψ x =
      realTicketBranchSign selected true (x data) (x phase) *
        ψ (Function.update x phase (realTicketBranchBit selected true (x phase))) := by
  let ticket := ticketOfBits bits (fun i => restrictBasis w x i.val)
  let selected := DyadicTickets.interval bits hbits ticket
  let word := realTicketControlledWord bits w data phase zero spare
  have hTicket : ticket.val = ticketNumber (restrictBasis w x) 0 bits := ticketOfBits_restrict ..
  have hSelected (i : Fin 6) : decide (DyadicTickets.inInterval bits i (ticketNumber (restrictBasis w x) 0 bits)) =
      decide (selected = i) := by
    rw [← hTicket]
    have hI : selected = i ↔ DyadicTickets.inInterval bits i ticket.val :=
      DyadicTickets.interval_eq_iff bits hbits ticket i
    by_cases hi : selected = i
    · simp [hi, hI.mp hi]
    · have hNo : ¬ DyadicTickets.inInterval bits i ticket.val := fun h => hi (hI.mpr h)
      simp [hi, hNo]
  have hEach (i : Fin 6) (φ : Qubits n → ℝ) (p : Bool) :
      RealInstr.evalWord (word i) φ (Function.update x phase p) =
        realTicketBranchSign i (decide (selected = i)) (x data) p *
          φ (Function.update x phase (realTicketBranchBit i (decide (selected = i)) p)) := by
    let y := Function.update x phase p
    have hRestrict := cvqcPrivate8_restrictBasis_update_external w phase hp x p
    have hy : y zero = false := by simpa only [y, Function.update_of_ne hpz.symm] using hx
    have hClean' : ∀ j, bits ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w y j = false := by
      exact fun j hj hJ => (congrFun hRestrict j).trans (hClean j hj hJ)
    have hE := eval_realTicketControlledWord bits hbits w data phase zero spare hd hp hz ha
      hdp hpz hda hpa hza i φ y hy hClean'
    simpa only [y, hRestrict, hSelected, Function.update_of_ne hdp, Function.update_self,
      Function.update_idem] using hE
  dsimp only
  unfold realTicketSelectorWord
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    ← List.append_assoc]
  change RealInstr.evalWord (word 0 ++ word 1 ++ word 2 ++ word 3 ++ word 4 ++ word 5) ψ x =
    realTicketBranchSign selected true (x data) (x phase) *
      ψ (Function.update x phase (realTicketBranchBit selected true (x phase)))
  conv_lhs => rw [← Function.update_eq_self phase x]
  simp only [RealInstr.evalWord_append, hEach]
  generalize selected = j
  fin_cases j <;> cases x data <;> cases x phase <;>
    simp [realTicketBranchSign, realTicketBranchBit]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRoutedLookupBasis


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The raw amplitude vector for a computational-basis assignment. -/
noncomputable def basisAmplitudes {n : ℕ} (x : Qubits n) : QState n := fun y => if y = x then 1 else 0

namespace NativeRoutedLookup

variable {m inputs outputs bits : ℕ}

/-- The basis permutation of a routed lookup. The output is updated by XOR
so the same permutation also acts on the argument of the amplitude function. -/
noncomputable def toggle (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) : Qubits m :=
  Steane.replaceBits (dataWire L) x (fun i => xor (x (dataWire L i)) (f i (record L x i)))

theorem toggle_inside (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) (i : Fin outputs) :
    toggle L f x (dataWire L i) = xor (x (dataWire L i)) (f i (record L x i)) :=
  Steane.replaceBits_inside _ _ _ i

theorem toggle_outside (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) (j : Fin m) (hj : ¬∃ i, dataWire L i = j) :
    toggle L f x j = x j :=
  Steane.replaceBits_outside _ _ _ _ hj

private theorem cvqcPrivate9_dataWire_prefix (L : Layout m inputs outputs bits)
    (j : Fin (NativeProgramInterpreter.width outputs outputs bits)) (h : outputs ≤ j.val) :
    ¬∃ i, dataWire L i = L.lookup j := by
  rintro ⟨i, he⟩
  have hEq := congrArg Fin.val (L.lookup.injective he)
  change i.val = j.val at hEq
  exact Nat.not_lt_of_ge h (hEq ▸ i.isLt)

private theorem cvqcPrivate9_toggle_record (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) (i : Fin outputs) : record L (toggle L f x) i = record L x i := by
  funext j
  have hRec := cvqcPrivate9_dataWire_prefix L (NativeProgramInterpreter.recordWire outputs outputs bits i j)
    (by change outputs ≤ outputs + i.val * bits + j.val; omega)
  have hSource : toggle L f x ∘ L.gather.input = x ∘ L.gather.input := by
    funext k
    exact toggle_outside L f x _ (fun ⟨s, hs⟩ => L.input_ne_data k s hs.symm)
  simp only [record, toggle_outside L f x _ hRec, NativeWireGather.gathered, hSource]

theorem toggle_dirty (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) : dirty L (toggle L f x) ↔ dirty L x := by
  have hz := cvqcPrivate9_dataWire_prefix L (NativeProgramInterpreter.zeroWire outputs outputs bits)
    (by change outputs ≤ outputs + outputs * bits + bits + 3; omega)
  have ht := cvqcPrivate9_dataWire_prefix L (NativeProgramInterpreter.selectionWire outputs outputs bits)
    (by change outputs ≤ outputs + outputs * bits; omega)
  have hc (j : Fin (bits + 2)) := cvqcPrivate9_dataWire_prefix L (NativeProgramInterpreter.carryWire outputs outputs bits j)
    (by change outputs ≤ outputs + outputs * bits + 1 + j.val; omega)
  have hCarry (j : Fin (bits + 2)) := toggle_outside L f x _ (hc j)
  simp only [dirty, NativeProgramInterpreter.dirty, Function.comp_apply, toggle_outside L f x _ hz,
    toggle_outside L f x _ ht, hCarry]

theorem toggle_involution (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) : toggle L f (toggle L f x) = x := by
  funext j
  by_cases hj : ∃ i, dataWire L i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [toggle_inside, toggle_inside, cvqcPrivate9_toggle_record]
    cases x (dataWire L i) <;> cases f i (record L x i) <;> rfl
  · rw [toggle_outside L f _ j hj, toggle_outside L f _ j hj]

/-- A clean basis input is carried to exactly one updated basis assignment. -/
theorem run_basis (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) (hx : ¬dirty L x) :
    runLayered (circuit L f) (basisAmplitudes x) = basisAmplitudes (toggle L f x) := by
  have hClean (y : Qubits m) (hy : dirty L y) : basisAmplitudes x y = 0 := by
    simp [basisAmplitudes, show y ≠ x from fun he => hx (he ▸ hy)]
  funext y
  by_cases hy : dirty L y
  · rw [circuit_clean L f _ hClean y hy]
    have hn : y ≠ toggle L f x := fun he => hx ((toggle_dirty L f x).mp (he ▸ hy))
    simp [basisAmplitudes, hn]
  · rw [run_circuit L f _ hClean y hy]
    change basisAmplitudes x (toggle L f y) = _
    have he : toggle L f y = x ↔ y = toggle L f x := by
      constructor
      · intro h
        rw [← h, toggle_involution]
      · intro h
        rw [h, toggle_involution]
    simp [basisAmplitudes, he]

end NativeRoutedLookup

namespace NativeWireGather

theorem run_basis {m inputs outputs : ℕ} (L : Layout m inputs outputs) (x : Qubits m) :
    runLayered (circuit L) (basisAmplitudes x) = basisAmplitudes (gatherBasis L x) := by
  funext y
  rw [run_circuit]
  have he : gatherBasis L y = x ↔ y = gatherBasis L x := by
    constructor
    · intro h
      rw [← h, gatherBasis_involution]
    · intro h
      rw [h, gatherBasis_involution]
  simp [basisAmplitudes, he]

end NativeWireGather

namespace Steane

private theorem cvqcPrivate9_instr_zero {n : ℕ} (g : Instr n) : g.apply (fun _ => 0) = fun _ => 0 := by
  cases g <;> funext x <;> simp [Instr.apply, apply1, cnotState]

private theorem cvqcPrivate9_runLayer_zero {n : ℕ} (l : List (Instr n)) : runLayer l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons g gs ih => simpa only [runLayer, List.foldl_cons, cvqcPrivate9_instr_zero] using ih

theorem runLayered_zero {n : ℕ} (c : Layered n) : runLayered c (fun _ => 0) = fun _ => 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih => simpa only [runLayered, List.foldl_cons, cvqcPrivate9_runLayer_zero] using ih

/-- Lift basis-vector correctness through an arbitrary injective wire placement. -/
theorem runEmbedded_basis {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (x : Qubits m) (y : Qubits n)
    (h : runLayered c (basisAmplitudes (x ∘ e)) = basisAmplitudes y) :
    runLayered (embedCircuit e c) (basisAmplitudes x) = basisAmplitudes (replaceBits e x y) := by
  funext z
  rw [runEmbedded_apply]
  by_cases hOutside : ∀ j, (¬∃ a, e a = j) → z j = x j
  · have hFiber : (fun a => basisAmplitudes x (replaceBits e z a)) = basisAmplitudes (x ∘ e) := by
      funext a
      have he : replaceBits e z a = x ↔ a = x ∘ e := by
        constructor
        · intro ha
          funext i
          simpa only [replaceBits_inside, Function.comp_apply] using congrFun ha (e i)
        · intro ha
          funext j
          by_cases hj : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hj
            rw [replaceBits_inside, ha]
            rfl
          · rw [replaceBits_outside _ _ _ _ hj, hOutside _ hj]
      simp [basisAmplitudes, he]
    rw [hFiber, h]
    have he : z ∘ e = y ↔ z = replaceBits e x y := by
      constructor
      · intro ha
        funext j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          simpa only [replaceBits_inside, Function.comp_apply] using congrFun ha i
        · rw [replaceBits_outside _ _ _ _ hj, hOutside _ hj]
      · intro ha
        funext i
        simpa only [replaceBits_inside, Function.comp_apply] using congrFun ha (e i)
    simp [basisAmplitudes, he]
  · obtain ⟨j, hj⟩ := not_forall.mp hOutside
    obtain ⟨hj, hne⟩ := Classical.not_imp.mp hj
    have hFiber : (fun a => basisAmplitudes x (replaceBits e z a)) = fun _ => 0 := by
      funext a
      have ha : replaceBits e z a ≠ x := fun hEq =>
        hne ((replaceBits_outside _ _ _ _ hj).symm.trans (congrFun hEq j))
      simp [basisAmplitudes, ha]
    have hne' : z ≠ replaceBits e x y := fun he => hne ((congrFun he j).trans (replaceBits_outside _ _ _ _ hj))
    rw [hFiber, runLayered_zero]
    simp [basisAmplitudes, hne']

end Steane

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TupleFieldEmitter


set_option autoImplicit false

namespace QSampVerif.TupleFieldEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (discardExecution transferExecution)

private inductive cvqcPrivate10_Stack where
  | input | reversed | output
  deriving DecidableEq

private instance cvqcPrivate10_instFintypeStack : Fintype cvqcPrivate10_Stack where
  elems := {.input, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate10_Label (index : ℕ) where
  | readIndex (soFar : Fin (index + 1))
  | scan (remaining : Fin (index + 1))
  | clear | finish
  deriving DecidableEq, Fintype

private def cvqcPrivate10_decrease {index : ℕ} (remaining : Fin (index + 1)) : Fin (index + 1) :=
  ⟨remaining.val - 1, by have := remaining.isLt; omega⟩

private def cvqcPrivate10_fieldWrites {index : ℕ} (remaining : Fin (index + 1)) (b : Bool) :
    List (cvqcPrivate10_Stack × Bool) :=
  if remaining.val = 0 then [(.reversed, b)] else []

private def cvqcPrivate10_atDelimiter {index : ℕ} (remaining : Fin (index + 1)) : cvqcPrivate10_Label index :=
  if remaining.val = 0 then .clear else .scan (cvqcPrivate10_decrease remaining)

private def cvqcPrivate10_advance {index : ℕ} (r : Fin (index + 1)) : Fin (index + 1) := Fin.ofNat _ (r.val + 1)

private def cvqcPrivate10_program {index : ℕ} : cvqcPrivate10_Label index → Stmt cvqcPrivate10_Stack (cvqcPrivate10_Label index)
  | .readIndex r => countUnary .input cvqcPrivate10_Label.readIndex cvqcPrivate10_advance (fun i => jump (.scan i))
      (fun _ => jump .finish) r
  | .scan r => onPop .input (fun lead => if lead then
      onPop .input (fun b => write (cvqcPrivate10_fieldWrites r b) (jump (.scan r))) (jump .finish)
      else jump (cvqcPrivate10_atDelimiter r)) (jump .finish)
  | .clear => sweep .input (fun _ => []) .clear (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate10_Config (index : ℕ) := Cfg cvqcPrivate10_Stack (cvqcPrivate10_Label index)
private abbrev cvqcPrivate10_Run {index : ℕ} (a b : cvqcPrivate10_Config index) (t : ℕ) :=
  EvalsToInTime (TM2.step cvqcPrivate10_program) a (some b) t

private def cvqcPrivate10_store (input rev out : Str) : Stacks cvqcPrivate10_Stack
  | .input => input
  | .reversed => rev
  | .output => out

private theorem cvqcPrivate10_input_update (input rev out tail : Str) :
    Function.update (cvqcPrivate10_store input rev out) .input tail = cvqcPrivate10_store tail rev out := by
  funext k
  cases k <;> rfl

private def cvqcPrivate10_readBit {index : ℕ} (r : Fin (index + 1)) (b : Bool) (tail rev : Str) :
    cvqcPrivate10_Run (cfg (.scan r) (cvqcPrivate10_store (true :: b :: tail) rev []))
      (cfg (.scan r) (cvqcPrivate10_store tail (if r.val = 0 then b :: rev else rev) [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate10_program (.scan r)) none _) = _
  rw [cvqcPrivate10_program, stepAux_onPop]
  change some (stepAux (onPop cvqcPrivate10_Stack.input (fun b =>
    write (cvqcPrivate10_fieldWrites r b) (jump (cvqcPrivate10_Label.scan r))) (jump (cvqcPrivate10_Label.finish : cvqcPrivate10_Label index))) (some true)
    (Function.update (cvqcPrivate10_store (true :: b :: tail) rev []) .input (b :: tail))) = _
  rw [cvqcPrivate10_input_update, stepAux_onPop]
  change some (stepAux (write (cvqcPrivate10_fieldWrites r b) (jump (cvqcPrivate10_Label.scan r))) (some b)
    (Function.update (cvqcPrivate10_store (b :: tail) rev []) .input tail)) = _
  rw [cvqcPrivate10_input_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> by_cases h : r.val = 0 <;> simp [cvqcPrivate10_fieldWrites, h, deposit, cvqcPrivate10_store]

private def cvqcPrivate10_readDelimiter {index : ℕ} (r : Fin (index + 1)) (tail rev : Str) :
    cvqcPrivate10_Run (cfg (.scan r) (cvqcPrivate10_store (false :: tail) rev []))
      (cfg (cvqcPrivate10_atDelimiter r) (cvqcPrivate10_store tail rev [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate10_program (.scan r)) none _) = _
  rw [cvqcPrivate10_program, stepAux_onPop]
  change some (stepAux (jump (cvqcPrivate10_atDelimiter r)) (some false)
    (Function.update (cvqcPrivate10_store (false :: tail) rev []) .input tail)) = _
  rw [cvqcPrivate10_input_update, stepAux_jump]

private def cvqcPrivate10_readField {index : ℕ} (r : Fin (index + 1)) (field tail rev : Str) :
    cvqcPrivate10_Run (cfg (.scan r) (cvqcPrivate10_store (selfDelim field ++ tail) rev []))
      (cfg (cvqcPrivate10_atDelimiter r) (cvqcPrivate10_store tail (if r.val = 0 then field.reverse ++ rev else rev) []))
      (field.length + 1) := by
  induction field generalizing rev with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append, ite_self]
    exact cvqcPrivate10_readDelimiter r tail rev
  | cons b field ih =>
    change cvqcPrivate10_Run (cfg (.scan r) (cvqcPrivate10_store (true :: b :: selfDelim field ++ tail) rev [])) _ _
    have h := thenRun (cvqcPrivate10_readBit r b (selfDelim field ++ tail) rev) (ih _)
    by_cases hr : r.val = 0
    · simpa [hr, List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h
    · simpa [hr, Nat.add_comm 1] using h

private theorem cvqcPrivate10_selfDelim_length (field : Str) : (selfDelim field).length = 2 * field.length + 1 := by
  induction field with
  | nil => rfl
  | cons b field ih =>
    change (true :: b :: selfDelim field).length = _
    simp only [List.length_cons, ih]
    omega

private def cvqcPrivate10_skipFields {index : ℕ} (before : List Str) (hIndex : before.length ≤ index) (tail : Str) :
    cvqcPrivate10_Run (index := index)
      (cfg (.scan ⟨before.length, Nat.lt_succ_of_le hIndex⟩) (cvqcPrivate10_store (tup before ++ tail) [] []))
      (cfg (.scan 0) (cvqcPrivate10_store tail [] [])) (tup before).length := by
  induction before with
  | nil => exact EvalsToInTime.refl _ _
  | cons field before ih =>
    let r : Fin (index + 1) := ⟨(field :: before).length, Nat.lt_succ_of_le hIndex⟩
    have hr : r.val ≠ 0 := by simp [r]
    have hPred : cvqcPrivate10_decrease r = ⟨before.length, by simp at hIndex; omega⟩ := by
      apply Fin.ext
      simp [r, cvqcPrivate10_decrease]
    have hFirst := cvqcPrivate10_readField r field (tup before ++ tail) []
    simp only [hr, if_false, cvqcPrivate10_atDelimiter, hPred] at hFirst
    have hTail := ih (by simp at hIndex; omega)
    have h := thenRun hFirst hTail
    simp only [tup, List.flatMap_cons, List.append_assoc, List.length_append, cvqcPrivate10_selfDelim_length]
    change cvqcPrivate10_Run (cfg (.scan r) (cvqcPrivate10_store (selfDelim field ++ ((before.flatMap selfDelim) ++ tail)) [] []))
      (cfg (.scan 0) (cvqcPrivate10_store tail [] [])) _
    exact weaken h (by unfold tup; omega)

private def cvqcPrivate10_final (index : ℕ) (out : Str) : cvqcPrivate10_Config index := ⟨none, none, cvqcPrivate10_store [] [] out⟩

private def cvqcPrivate10_finishRun (index : ℕ) (data rev : Str) :
    cvqcPrivate10_Run (cfg (cvqcPrivate10_Label.clear : cvqcPrivate10_Label index) (cvqcPrivate10_store data rev [])) (cvqcPrivate10_final index rev.reverse)
      ((data.length + 1) + (rev.length + 1)) := by
  let S := cvqcPrivate10_store data rev []
  let T := cvqcPrivate10_store [] rev []
  have hClear := discardExecution cvqcPrivate10_program cvqcPrivate10_Stack.input (cvqcPrivate10_Label.clear : cvqcPrivate10_Label index) (jump .finish) rfl S
  rw [show Function.update S .input [] = T from cvqcPrivate10_input_update _ _ _ _, stepAux_jump] at hClear
  have hOut := transferExecution cvqcPrivate10_program cvqcPrivate10_Stack.reversed cvqcPrivate10_Stack.output (cvqcPrivate10_Label.finish : cvqcPrivate10_Label index)
    .halt rfl (by decide) T
  have hStore : Function.update (Function.update T .reversed []) .output
      ((T .reversed).reverse ++ T .output) = cvqcPrivate10_store [] [] rev.reverse := by
    funext k
    cases k <;> simp [T, cvqcPrivate10_store]
  rw [hStore] at hOut
  exact thenRun hClear hOut

private def cvqcPrivate10_initial (index : ℕ) (input : Str) : cvqcPrivate10_Config index :=
  cfg (.scan ⟨index, Nat.lt_succ_self _⟩) (cvqcPrivate10_store input [] [])

private def cvqcPrivate10_extractAtRun (index : ℕ) (before : List Str) (hIndex : before.length ≤ index)
    (field tail : Str) :
    let input := tup before ++ selfDelim field ++ tail
    cvqcPrivate10_Run (cfg (.scan ⟨before.length, Nat.lt_succ_of_le hIndex⟩) (cvqcPrivate10_store input [] []))
      (cvqcPrivate10_final index field) (3 * (input.length + 1)) := by
  let input := tup before ++ selfDelim field ++ tail
  have hBefore := cvqcPrivate10_skipFields (index := index) before hIndex (selfDelim field ++ tail)
  have hStart : cvqcPrivate10_Run (cfg (.scan ⟨before.length, Nat.lt_succ_of_le hIndex⟩) (cvqcPrivate10_store input [] []))
      (cfg (.scan 0) (cvqcPrivate10_store (selfDelim field ++ tail) [] [])) (tup before).length := by
    simpa only [input, List.append_assoc] using hBefore
  have hField := cvqcPrivate10_readField (0 : Fin (index + 1)) field tail []
  have hField' : cvqcPrivate10_Run (index := index) (cfg (.scan 0) (cvqcPrivate10_store (selfDelim field ++ tail) [] []))
      (cfg .clear (cvqcPrivate10_store tail field.reverse [])) (field.length + 1) := by
    simpa [cvqcPrivate10_atDelimiter] using hField
  have h := thenRun (thenRun hStart hField') (cvqcPrivate10_finishRun index tail field.reverse)
  rw [List.reverse_reverse] at h
  apply weaken h
  simp only [List.length_reverse, List.length_append, cvqcPrivate10_selfDelim_length]
  omega

private def cvqcPrivate10_extractRun (index : ℕ) (before : List Str) (hIndex : before.length = index)
    (field tail : Str) :
    let input := tup before ++ selfDelim field ++ tail
    cvqcPrivate10_Run (cvqcPrivate10_initial index input) (cvqcPrivate10_final index field) (3 * (input.length + 1)) := by
  simpa [cvqcPrivate10_initial, hIndex] using cvqcPrivate10_extractAtRun index before hIndex.le field tail

private theorem cvqcPrivate10_iterate_advance {index : ℕ} (n : ℕ) (h : n ≤ index) :
    (cvqcPrivate10_advance^[n] (0 : Fin (index + 1))) = ⟨n, Nat.lt_succ_of_le h⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply Fin.ext
    change (n + 1) % (index + 1) = n + 1
    exact Nat.mod_eq_of_lt (by omega)

private def cvqcPrivate10_readIndexRun (index n : ℕ) (hN : n ≤ index) (input : Str) :
    cvqcPrivate10_Run (cfg (.readIndex (0 : Fin (index + 1))) (cvqcPrivate10_store (encNat n ++ input) [] []))
      (cfg (.scan ⟨n, Nat.lt_succ_of_le hN⟩) (cvqcPrivate10_store input [] [])) (n + 1) := by
  let S := cvqcPrivate10_store (encNat n ++ input) [] []
  have h := countUnaryExecution cvqcPrivate10_program cvqcPrivate10_Stack.input (cvqcPrivate10_Label.readIndex (index := index)) cvqcPrivate10_advance
    (fun i => jump (.scan i)) (fun _ => jump .finish) (fun _ => rfl) 0 S n input (by simp [S, cvqcPrivate10_store, encNat])
  rwa [cvqcPrivate10_iterate_advance n hN, stepAux_jump, cvqcPrivate10_input_update] at h

private def cvqcPrivate10_indexedRun (index : ℕ) (before : List Str) (hIndex : before.length ≤ index) (field tail : Str) :
    let fields := tup before ++ selfDelim field ++ tail
    let input := encNat before.length ++ fields
    cvqcPrivate10_Run (cfg (.readIndex (0 : Fin (index + 1))) (cvqcPrivate10_store input [] []))
      (cvqcPrivate10_final index field) (4 * (input.length + 1)) := by
  let fields := tup before ++ selfDelim field ++ tail
  have h := thenRun (cvqcPrivate10_readIndexRun index before.length hIndex fields) (cvqcPrivate10_extractAtRun index before hIndex field tail)
  apply weaken h
  have hHeader : (encNat before.length).length = before.length + 1 := by simp [encNat]
  simp only [List.length_append, hHeader]
  omega

private theorem cvqcPrivate10_clockRun {index : ℕ} {a b : cvqcPrivate10_Config index} {cap : ℕ} (h : cvqcPrivate10_Run a b cap)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ cap, (flip bind (TM2.step cvqcPrivate10_program))^[t + 1] (some a) = some b := by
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

/-- A fixed tuple position can be extracted in polynomial time without decoding its payload. -/
theorem extractField_polytime (index : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (before : List Str), before.length = index → ∀ (field tail : Str),
        f (tup before ++ selfDelim field ++ tail) = field := by
  let I := {before : List Str // before.length = index} × Str × Str
  let inp (p : I) := tup p.1.val ++ selfDelim p.2.1 ++ p.2.2
  let out (p : I) := p.2.1
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 3) ^ 2, ∃ cf : cvqcPrivate10_Config index,
        (flip bind (TM2.step cvqcPrivate10_program))^[t + 1] (some (cvqcPrivate10_initial index (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 3 * (L + 1) ≤ (L + 3) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h := cvqcPrivate10_extractRun index p.1.val p.1.property p.2.1 p.2.2
    obtain ⟨t, ht, hr⟩ := cvqcPrivate10_clockRun (weaken h hBound) rfl rfl
    exact ⟨t, ht, cvqcPrivate10_final index (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate10_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate10_program (.scan ⟨index, Nat.lt_succ_self _⟩)
    3 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate10_Stack => ([] : Str)) .input (inp p) =
          cvqcPrivate10_store (inp p) [] [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate10_initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun before h field tail => hs (⟨before, h⟩, field, tail)⟩

/-- Read a unary index bounded by a fixed maximum and select that tuple field. -/
theorem extractFieldWithIndex_polytime (bound : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (before : List Str), before.length ≤ bound → ∀ (field tail : Str),
        f (encNat before.length ++ (tup before ++ selfDelim field ++ tail)) = field := by
  let I := {before : List Str // before.length ≤ bound} × Str × Str
  let inp (p : I) := encNat p.1.val.length ++ (tup p.1.val ++ selfDelim p.2.1 ++ p.2.2)
  let out (p : I) := p.2.1
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 4) ^ 2, ∃ cf : cvqcPrivate10_Config bound,
        (flip bind (TM2.step cvqcPrivate10_program))^[t + 1]
          (some (cfg (.readIndex 0) (cvqcPrivate10_store (inp p) [] []))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 4 * (L + 1) ≤ (L + 4) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h := cvqcPrivate10_indexedRun bound p.1.val p.1.property p.2.1 p.2.2
    obtain ⟨t, ht, hr⟩ := cvqcPrivate10_clockRun (weaken h hBound) rfl rfl
    exact ⟨t, ht, cvqcPrivate10_final bound (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate10_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate10_program (.readIndex (0 : Fin (bound + 1)))
    4 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate10_Stack => ([] : Str)) .input (inp p) =
          cvqcPrivate10_store (inp p) [] [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun before h field tail => hs (⟨before, h⟩, field, tail)⟩

end QSampVerif.TupleFieldEmitter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RepeatEmitter


set_option autoImplicit false

namespace QSampVerif.RepeatEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

/-- The string obtained by writing a payload the specified number of times. -/
def repeatPayload (count : ℕ) (payload : Str) : Str := (List.replicate count payload).flatten

theorem repeatPayload_length (count : ℕ) (payload : Str) :
    (repeatPayload count payload).length = count * payload.length := by
  induction count with
  | zero => simp [repeatPayload]
  | succ count ih =>
    rw [repeatPayload, List.replicate_succ, List.flatten_cons, List.length_append, ← repeatPayload,
      ih, Nat.succ_mul, Nat.add_comm]

private inductive cvqcPrivate11_Stack where
  | input | count | scratch | reversed | output
  deriving DecidableEq

private instance cvqcPrivate11_instFintypeStack : Fintype cvqcPrivate11_Stack where
  elems := {.input, .count, .scratch, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate11_Label where
  | read | next | copy | restore | clear | finish
  deriving DecidableEq

private instance cvqcPrivate11_instFintypeLabel : Fintype cvqcPrivate11_Label where
  elems := {.read, .next, .copy, .restore, .clear, .finish}
  complete l := by cases l <;> decide

private def cvqcPrivate11_copyWrites (bit : Bool) : List (cvqcPrivate11_Stack × Bool) := [(.scratch, bit), (.reversed, bit)]

private def cvqcPrivate11_program : cvqcPrivate11_Label → Stmt cvqcPrivate11_Stack cvqcPrivate11_Label
  | .read => scanUnary .input [(.count, true)] .read (jump .next)
  | .next => onPop .count (fun _ => jump .copy) (jump .clear)
  | .copy => sweep .input cvqcPrivate11_copyWrites .copy (jump .restore)
  | .restore => sweep .scratch (fun b => [(.input, b)]) .restore (jump .next)
  | .clear => sweep .input (fun _ => []) .clear (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate11_Config := Cfg cvqcPrivate11_Stack cvqcPrivate11_Label
private abbrev cvqcPrivate11_Run (a b : cvqcPrivate11_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate11_program) a (some b) t

private def cvqcPrivate11_store (input count tmp rev out : Str) : Stacks cvqcPrivate11_Stack
  | .input => input
  | .count => count
  | .scratch => tmp
  | .reversed => rev
  | .output => out

private def cvqcPrivate11_live (input : Str) (count : ℕ) (rev : Str) : Stacks cvqcPrivate11_Stack :=
  cvqcPrivate11_store input (unary count) [] rev []

private def cvqcPrivate11_initial (input : Str) : cvqcPrivate11_Config := cfg .read (cvqcPrivate11_live input 0 [])

private def cvqcPrivate11_final (out : Str) : cvqcPrivate11_Config := ⟨none, none, cvqcPrivate11_store [] [] [] [] out⟩

private def cvqcPrivate11_readRun (count : ℕ) (payload : Str) :
    cvqcPrivate11_Run (cvqcPrivate11_initial (encNat count ++ payload)) (cfg .next (cvqcPrivate11_live payload count [])) (count + 1) := by
  let S := cvqcPrivate11_live (encNat count ++ payload) 0 []
  have h := scanUnaryExecution cvqcPrivate11_program cvqcPrivate11_Stack.input [(cvqcPrivate11_Stack.count, true)] .read (jump .next)
    rfl (by simp) S count payload (by simp [S, cvqcPrivate11_live, cvqcPrivate11_store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate count [(cvqcPrivate11_Stack.count, true)]).flatten
      (Function.update S .input payload) = cvqcPrivate11_live payload count [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, cvqcPrivate11_live, unary, cvqcPrivate11_store]
  rwa [hStore] at h

private def cvqcPrivate11_consumeCount (n : ℕ) (payload rev : Str) :
    cvqcPrivate11_Run (cfg .next (cvqcPrivate11_live payload (n + 1) rev)) (cfg .copy (cvqcPrivate11_live payload n rev)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate11_program .next) none _) = _
  rw [cvqcPrivate11_program, stepAux_onPop]
  change some (stepAux (jump cvqcPrivate11_Label.copy) (some true)
    (Function.update (cvqcPrivate11_live payload (n + 1) rev) .count (unary n))) = _
  rw [stepAux_jump]
  congr 2
  funext k
  cases k <;> simp [cvqcPrivate11_live, cvqcPrivate11_store]

private def cvqcPrivate11_copyPayload (n : ℕ) (payload rev : Str) :
    cvqcPrivate11_Run (cfg .copy (cvqcPrivate11_live payload n rev)) (cfg .next (cvqcPrivate11_live payload n (payload.reverse ++ rev)))
      (2 * (payload.length + 1)) := by
  let S := cvqcPrivate11_live payload n rev
  let T := cvqcPrivate11_store [] (unary n) payload.reverse (payload.reverse ++ rev) []
  have h := sweepExecution cvqcPrivate11_program cvqcPrivate11_Stack.input cvqcPrivate11_copyWrites .copy (jump .restore) rfl (by
    intro bit k hk
    have he : k = (.scratch, bit) ∨ k = (.reversed, bit) := by simpa [cvqcPrivate11_copyWrites] using hk
    rcases he with rfl | rfl
    · change cvqcPrivate11_Stack.scratch ≠ cvqcPrivate11_Stack.input
      decide
    · change cvqcPrivate11_Stack.reversed ≠ cvqcPrivate11_Stack.input
      decide) S
  have hStore : deposit ((S .input).flatMap cvqcPrivate11_copyWrites) (Function.update S .input []) = T := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S, T, cvqcPrivate11_live, cvqcPrivate11_store, cvqcPrivate11_copyWrites, List.flatMap_eq_nil_iff]
  rw [hStore, stepAux_jump] at h
  have hRest := transferExecution cvqcPrivate11_program cvqcPrivate11_Stack.scratch cvqcPrivate11_Stack.input .restore (jump .next)
    rfl (by decide) T
  have hDone : Function.update (Function.update T .scratch []) .input
      ((T .scratch).reverse ++ T .input) = cvqcPrivate11_live payload n (payload.reverse ++ rev) := by
    funext k
    cases k <;> simp [T, cvqcPrivate11_live, cvqcPrivate11_store]
  rw [hDone, stepAux_jump] at hRest
  simpa [S, T, cvqcPrivate11_live, cvqcPrivate11_store, two_mul] using thenRun h hRest

private def cvqcPrivate11_repeatRun (count : ℕ) (payload rev : Str) :
    cvqcPrivate11_Run (cfg .next (cvqcPrivate11_live payload count rev))
      (cfg .clear (cvqcPrivate11_live payload 0 ((repeatPayload count payload).reverse ++ rev)))
      (count * (1 + 2 * (payload.length + 1)) + 1) := by
  induction count generalizing rev with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    apply oneStep
    change some (stepAux (cvqcPrivate11_program .next) none _) = _
    rw [cvqcPrivate11_program, stepAux_onPop]
    rfl
  | succ n ih =>
    have h := thenRun (thenRun (cvqcPrivate11_consumeCount n payload rev) (cvqcPrivate11_copyPayload n payload rev))
      (ih (payload.reverse ++ rev))
    simp only [repeatPayload, List.replicate_succ, List.flatten_cons, List.reverse_append,
      List.append_assoc]
    rw [Nat.succ_mul n (1 + 2 * (payload.length + 1))]
    exact weaken h (by omega)

private def cvqcPrivate11_finishRun (payload rev : Str) :
    cvqcPrivate11_Run (cfg .clear (cvqcPrivate11_live payload 0 rev)) (cvqcPrivate11_final rev.reverse)
      ((payload.length + 1) + (rev.length + 1)) := by
  let S := cvqcPrivate11_live payload 0 rev
  let T := cvqcPrivate11_store [] [] [] rev []
  have hClear := discardExecution cvqcPrivate11_program cvqcPrivate11_Stack.input .clear (jump .finish) rfl S
  have hT : Function.update S .input [] = T := by funext k; cases k <;> rfl
  rw [hT, stepAux_jump] at hClear
  have hTransfer := transferExecution cvqcPrivate11_program cvqcPrivate11_Stack.reversed cvqcPrivate11_Stack.output .finish .halt rfl
    (by decide) T
  have hZ : Function.update (Function.update T .reversed []) .output
      ((T .reversed).reverse ++ T .output) = cvqcPrivate11_store [] [] [] [] rev.reverse := by
    funext k
    cases k <;> simp [T, cvqcPrivate11_store]
  rw [hZ] at hTransfer
  exact thenRun hClear hTransfer

private def cvqcPrivate11_totalRun (count : ℕ) (payload : Str) :
    cvqcPrivate11_Run (cvqcPrivate11_initial (encNat count ++ payload)) (cvqcPrivate11_final (repeatPayload count payload))
      (10 * ((encNat count ++ payload).length + 1) ^ 2) := by
  let rev := (repeatPayload count payload).reverse
  have hFirst := cvqcPrivate11_readRun count payload
  have hLoop := cvqcPrivate11_repeatRun count payload []
  rw [List.append_nil] at hLoop
  have h := thenRun (thenRun hFirst hLoop) (cvqcPrivate11_finishRun payload rev)
  rw [show rev.reverse = repeatPayload count payload from List.reverse_reverse _] at h
  apply weaken h
  simp only [rev, List.length_reverse, repeatPayload_length, encNat, List.length_append,
    List.length_replicate, List.length_singleton]
  nlinarith [Nat.zero_le (count * payload.length)]

private theorem cvqcPrivate11_clockRun {a b : cvqcPrivate11_Config} {T : ℕ} (h : cvqcPrivate11_Run a b T)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ T, (flip bind (TM2.step cvqcPrivate11_program))^[t + 1] (some a) = some b := by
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

/-- A polynomial-time string machine repeats its payload after a terminated unary count. -/
theorem repeatPayload_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n payload, f (encNat n ++ payload) = repeatPayload n payload := by
  let inp (p : ℕ × Str) := encNat p.1 ++ p.2
  let out (p : ℕ × Str) := repeatPayload p.1 p.2
  have hClock (p : ℕ × Str) :
      ∃ t ≤ ((inp p).length + 10) ^ 3, ∃ cf : cvqcPrivate11_Config,
        (flip bind (TM2.step cvqcPrivate11_program))^[t + 1] (some (cvqcPrivate11_initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hCap : 10 * (L + 1) ^ 2 ≤ (L + 10) ^ 3 := by
      rw [pow_succ' (L + 10) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨t, ht, hr⟩ := cvqcPrivate11_clockRun (weaken (cvqcPrivate11_totalRun p.1 p.2) hCap) rfl rfl
    exact ⟨t, ht, cvqcPrivate11_final (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate11_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate11_program .read 10 3 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate11_Stack => ([] : Str)) .input (inp p) =
          cvqcPrivate11_live (inp p) 0 [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate11_initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n payload => hs (n, payload)⟩

end QSampVerif.RepeatEmitter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeClassicalFiber


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate12_apply1_smul {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) (c : ℂ) (ψ : QState n) :
    apply1 U i (c • ψ) = c • apply1 U i ψ := by
  funext x
  simp only [apply1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem cvqcPrivate12_instr_smul {n : ℕ} (g : Instr n) (c : ℂ) (ψ : QState n) :
    g.apply (c • ψ) = c • g.apply ψ := by
  cases g
  · exact cvqcPrivate12_apply1_smul _ _ _ _
  · exact cvqcPrivate12_apply1_smul _ _ _ _
  · exact cvqcPrivate12_apply1_smul _ _ _ _
  · exact cvqcPrivate12_apply1_smul _ _ _ _
  · rfl

private theorem cvqcPrivate12_runLayer_smul {n : ℕ} (l : List (Instr n)) (c : ℂ) (ψ : QState n) :
    runLayer l (c • ψ) = c • runLayer l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change runLayer gs (g.apply (c • ψ)) = c • runLayer gs (g.apply ψ)
    rw [cvqcPrivate12_instr_smul, ih]

private theorem cvqcPrivate12_runLayered_smul {n : ℕ} (p : Layered n) (c : ℂ) (ψ : QState n) :
    runLayered p (c • ψ) = c • runLayered p ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    change runLayered ls (runLayer l (c • ψ)) = c • runLayered ls (runLayer l ψ)
    rw [cvqcPrivate12_runLayer_smul, ih]

/-- A basis-state computation can run inside an arbitrary surrounding quantum
state, provided its own input register is initialized to the specified basis
assignment. Every outside amplitude is carried through unchanged. -/
theorem Steane.runEmbedded_classicalFiber {n m : ℕ} (e : Fin n ↪ Fin m) (p : Layered n)
    (a b : Qubits n) (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ e ≠ a → ψ x = 0) :
    runLayered (Steane.embedCircuit e p) ψ =
      fun x => if x ∘ e = b then ψ (Steane.replaceBits e x a) else 0 := by
  classical
  funext x
  rw [Steane.runEmbedded_apply]
  have hFiber : (fun y => ψ (Steane.replaceBits e x y)) =
      ψ (Steane.replaceBits e x a) • basisAmplitudes a := by
    funext y
    by_cases he : y = a
    · subst y
      simp [basisAmplitudes]
    · have hy : Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside _ _ _)
      simp [basisAmplitudes, he, hψ _ (by rwa [hy])]
  rw [hFiber, cvqcPrivate12_runLayered_smul, hp]
  by_cases he : x ∘ e = b <;> simp [basisAmplitudes, he]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeProgrammableReadout


set_option autoImplicit false

namespace QSampVerif.NativeProgrammableReadout

open QAlgorithms QAlgorithms.Complexity

/-- Data, fresh report bits, and a one-hot wire address for each report bit. -/
abbrev width (data reports : ℕ) := NativeProgramInterpreter.width (data + reports) reports data

private abbrev cvqcPrivate13_dataWire (data reports : ℕ) : Fin data ↪ Fin (data + reports) :=
  Fin.castAddEmb reports

private abbrev cvqcPrivate13_reportWire (data reports : ℕ) : Fin reports ↪ Fin (data + reports) :=
  Fin.natAddEmb data

/-- Ordered fixed report wires that may be measured by a RoundStep. -/
def report (data reports : ℕ) : Fin reports ↪ Fin (width data reports) :=
  (cvqcPrivate13_reportWire data reports).trans (NativeProgramInterpreter.dataWire (data + reports) reports data)

/-- No addressed source means that the already-initialized report is left at zero. -/
def address {data : ℕ} (selected : Option (Fin data)) (i : Fin data) : Bool :=
  decide (selected = some i)

theorem address_injective (data : ℕ) : Function.Injective (@address data) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have he := congrFun h j
      simp [address] at he
  | some i =>
    have he := congrFun h i
    have hi : b = some i := by simpa [address, eq_comm] using he
    exact hi.symm

private theorem cvqcPrivate13_disjoint_wires (data reports : ℕ) (i : Fin data) (j : Fin reports) :
    cvqcPrivate13_dataWire data reports i ≠ cvqcPrivate13_reportWire data reports j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = data + j.val at he
  have hi := i.isLt
  omega

def cnot {data reports : ℕ} (s : Fin reports) (i : Fin data) : Instr (data + reports) :=
  .cnot (cvqcPrivate13_dataWire data reports i) (cvqcPrivate13_reportWire data reports s) (cvqcPrivate13_disjoint_wires data reports i s)

def row {data reports : ℕ} (s : Fin reports) (i : Fin data) :
    NativeProgramInterpreter.Row (data + reports) reports data :=
  ⟨s, address (some i), cnot s i⟩

def table (data reports : ℕ) : List (NativeProgramInterpreter.Row (data + reports) reports data) :=
  (List.finRange reports).flatMap (fun s => (List.finRange data).map (row s))

/-- Readouts are controlled by the runtime wire-address records. -/
def circuit (data reports : ℕ) : Layered (width data reports) :=
  NativeProgramInterpreter.circuit (table data reports)

/-- The readout effect on the underlying data and report register. It also
specifies how repeated source wires are handled. -/
def gatherLayout {data reports : ℕ} (route : Fin reports → Option (Fin data)) :
    NativeWireGather.Layout (data + reports) data reports :=
  ⟨cvqcPrivate13_dataWire data reports, cvqcPrivate13_reportWire data reports, cvqcPrivate13_disjoint_wires data reports, route⟩

private theorem cvqcPrivate13_filterMap_matches {α β : Type} [DecidableEq α] (xs : List α) (i : α) (g : α → β) :
    xs.filterMap (fun j => if i = j then some (g j) else none) = (xs.filter (· = i)).map g := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : i = j
    · subst j
      simp [ih]
    · simp [hj, Ne.symm hj, ih]

private theorem cvqcPrivate13_decode_slot {data reports : ℕ} (route : Fin reports → Option (Fin data)) (s : Fin reports) :
    ((List.finRange data).map (row s)).filterMap
      (fun r => if address (route r.slot) = r.code then some r.gate else none) =
      ((route s).map (cnot s)).toList := by
  rw [List.filterMap_map]
  have he : ((List.finRange data).filterMap (fun j => if address (route s) = address (some j)
      then some (cnot s j) else none)) =
      ((List.finRange data).filterMap (fun j => if route s = some j then some (cnot s j) else none)) := by
    apply List.filterMap_congr
    intro j _
    have h : address (route s) = address (some j) ↔ route s = some j :=
      (address_injective data).eq_iff
    simp only [h]
  change ((List.finRange data).filterMap (fun j => if address (route s) = address (some j)
    then some (cnot s j) else none)) = _
  rw [he]
  cases h : route s with
  | none => simp
  | some i =>
    simp only [Option.some.injEq, Option.map_some, Option.toList_some]
    rw [cvqcPrivate13_filterMap_matches, List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange data) (List.mem_finRange i)]
    rfl

private theorem cvqcPrivate13_decode_table {data reports : ℕ} (route : Fin reports → Option (Fin data)) :
    NativeProgramInterpreter.decodedWord (table data reports) (address ∘ route) =
      (List.finRange reports).filterMap (fun s => (route s).map (cnot s)) := by
  unfold NativeProgramInterpreter.decodedWord table
  rw [List.filterMap_flatMap]
  have h :
      ((List.finRange reports).flatMap fun s => ((List.finRange data).map (row s)).filterMap
        (fun r => if (address ∘ route) r.slot = r.code then some r.gate else none)) =
      (List.finRange reports).flatMap fun s => ((route s).map (cnot s)).toList :=
    List.flatMap_congr (fun s _ => cvqcPrivate13_decode_slot route s)
  rw [h]
  have hOpt (xs : List (Fin reports)) :
      (xs.flatMap fun s => ((route s).map (cnot s)).toList) =
        xs.filterMap (fun s => (route s).map (cnot s)) := by
    induction xs with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.flatMap_cons, List.filterMap_cons, ih]
      cases route s <;> rfl
  exact hOpt _

/-- Exact coherent readout routing on every supported program basis fiber. Only
the report wires change. They receive the XOR of their addressed source values. -/
theorem run_circuit {data reports : ℕ} (route : Fin reports → Option (Fin data))
    (ψ : QState (width data reports))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x → ψ x = 0)
    (x : Qubits (width data reports))
    (hx : ¬NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x)
    (hCode : ∀ s, NativeProgramInterpreter.readRecord (n := data + reports) x s = address (route s)) :
    runLayered (circuit data reports) ψ x =
      ψ (Steane.replaceBits (NativeProgramInterpreter.dataWire (data + reports) reports data) x
        (NativeWireGather.gatherBasis (gatherLayout route)
          (x ∘ NativeProgramInterpreter.dataWire (data + reports) reports data))) := by
  have hRead : NativeProgramInterpreter.readRecord (n := data + reports) x = address ∘ route := funext hCode
  rw [circuit, NativeProgramInterpreter.run_circuit _ ψ hψ x hx, hRead, cvqcPrivate13_decode_table]
  have h := NativeWireGather.run_circuit (gatherLayout route)
    (fun y => ψ (Steane.replaceBits (NativeProgramInterpreter.dataWire (data + reports) reports data) x y))
    (x ∘ NativeProgramInterpreter.dataWire (data + reports) reports data)
  rw [NativeWireGather.circuit, singletonLayers_run] at h
  exact h

/-- The source values that the requested report should contain. -/
def routedValue {data reports : ℕ} (route : Fin reports → Option (Fin data))
    (x : Qubits (width data reports)) : Qubits reports :=
  NativeWireGather.gathered (gatherLayout route)
    (x ∘ NativeProgramInterpreter.dataWire (data + reports) reports data)

/-- The report update changes only the measured bank. Data and address registers
remain in the same basis fiber. -/
theorem run_circuit_report {data reports : ℕ} (route : Fin reports → Option (Fin data))
    (ψ : QState (width data reports))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x → ψ x = 0)
    (x : Qubits (width data reports))
    (hx : ¬NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x)
    (hCode : ∀ s, NativeProgramInterpreter.readRecord (n := data + reports) x s = address (route s)) :
    runLayered (circuit data reports) ψ x =
      ψ (Steane.replaceBits (report data reports) x
        (fun s => xor (x (report data reports s)) (routedValue route x s))) := by
  rw [run_circuit route ψ hψ x hx hCode]
  apply congrArg ψ
  let emb := NativeProgramInterpreter.dataWire (data + reports) reports data
  let L := gatherLayout route
  let read := (fun s => xor (x (report data reports s)) (routedValue route x s))
  change Steane.replaceBits emb x (NativeWireGather.gatherBasis L (x ∘ emb)) =
    Steane.replaceBits (report data reports) x read
  funext j
  by_cases hData : ∃ k, emb k = j
  · obtain ⟨k, rfl⟩ := hData
    rw [Steane.replaceBits_inside]
    by_cases hReport : ∃ s, cvqcPrivate13_reportWire data reports s = k
    · obtain ⟨s, rfl⟩ := hReport
      exact (NativeWireGather.gatherBasis_output L (x ∘ emb) s).trans
        (Steane.replaceBits_inside (report data reports) x read s).symm
    · have hf : ¬∃ s, report data reports s = emb k := fun ⟨s, hs⟩ => hReport ⟨s, emb.injective hs⟩
      rw [NativeWireGather.gatherBasis_outside L _ _ hReport, Steane.replaceBits_outside _ _ _ _ hf]
      rfl
  · have hf : ¬∃ s, report data reports s = j := fun ⟨s, hs⟩ => hData ⟨cvqcPrivate13_reportWire data reports s, hs⟩
    rw [Steane.replaceBits_outside _ _ _ _ hData, Steane.replaceBits_outside _ _ _ _ hf]

/-- With clean report wires, every surviving output amplitude has exactly its
addressed source values in the report. This is the same computational-basis
projection as measuring the addressed data wires. -/
theorem run_circuit_cleanReport {data reports : ℕ} (route : Fin reports → Option (Fin data))
    (ψ : QState (width data reports))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x → ψ x = 0)
    (hReport : ∀ x, (∃ s, x (report data reports s) = true) → ψ x = 0)
    (x : Qubits (width data reports))
    (hx : ¬NativeProgramInterpreter.dirty (n := data + reports) (slots := reports) (bits := data) x)
    (hCode : ∀ s, NativeProgramInterpreter.readRecord (n := data + reports) x s = address (route s)) :
    runLayered (circuit data reports) ψ x =
      if x ∘ report data reports = routedValue route x then
        ψ (Steane.replaceBits (report data reports) x (fun _ => false)) else 0 := by
  classical
  rw [run_circuit_report route ψ hψ x hx hCode]
  by_cases he : x ∘ report data reports = routedValue route x
  · rw [if_pos he]
    have hf : (fun s => xor (x (report data reports s)) (routedValue route x s)) = fun _ => false := by
      funext s
      rw [← he]
      change xor (x (report data reports s)) (x (report data reports s)) = false
      cases x (report data reports s) <;> rfl
    rw [hf]
  · rw [if_neg he]
    apply hReport
    have hn : ¬∀ s, x (report data reports s) = routedValue route x s := fun h => he (funext h)
    obtain ⟨s, hs⟩ := not_forall.mp hn
    refine ⟨s, ?_⟩
    rw [Steane.replaceBits_inside]
    cases h1 : x (report data reports s) <;> cases h2 : routedValue route x s <;> simp_all

theorem circuit_valid (data reports : ℕ) : ∀ l ∈ circuit data reports, LayerOk l :=
  NativeProgramInterpreter.circuit_valid _

theorem circuit_numInstr_le (data reports : ℕ) :
    numInstr (circuit data reports) ≤ reports * data * (2 * (2 + 35 * (126 * (data + 1) + 92)) + 75) := by
  have hLen (xs : List (Fin reports)) : (xs.flatMap fun s => (List.finRange data).map (row s)).length =
      xs.length * data := by
    induction xs with
    | nil => simp
    | cons s ss ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have ht : (table data reports).length = reports * data := by
    simpa only [table, List.length_finRange] using hLen (List.finRange reports)
  simpa only [circuit, ht] using NativeProgramInterpreter.circuit_numInstr_le (table data reports)

end QSampVerif.NativeProgrammableReadout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TranscriptFieldSelector


set_option autoImplicit false

namespace QSampVerif.TranscriptFieldSelector

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2 QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (discardExecution transferExecution)

private inductive cvqcPrivate14_Stack where
  | input | index | reversed | output
  deriving DecidableEq

private instance cvqcPrivate14_instFintypeStack : Fintype cvqcPrivate14_Stack where
  elems := {.input, .index, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate14_Label where
  | read | choose | field (capture : Bool) | clear | finish | countPair (second : Bool)
  deriving DecidableEq, Fintype

private def cvqcPrivate14_program : cvqcPrivate14_Label → Stmt cvqcPrivate14_Stack cvqcPrivate14_Label
  | .read => onPop .input (fun b => if b then write [(.index, true)] (jump .read) else jump .choose)
      (jump .finish)
  | .choose => onPop .index (fun _ => jump (.field false)) (jump (.field true))
  | .field capture => onPop .input (fun lead => if lead then
      onPop .input (fun b => write (if capture then [(.reversed, b)] else []) (jump (.field capture)))
        (jump .finish)
      else jump (if capture then .clear else .choose)) (jump .finish)
  | .clear => sweep .input (fun _ => []) .clear (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt
  | .countPair second => onPop .input (fun lead => if lead then
      onPop .input (fun _ => jump (.countPair second)) .halt
      else write (if second then [(.output, true)] else []) (jump (.countPair (!second)))) .halt

private abbrev cvqcPrivate14_Config := Cfg cvqcPrivate14_Stack cvqcPrivate14_Label
private abbrev cvqcPrivate14_Run (a b : cvqcPrivate14_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate14_program) a (some b) t

private def cvqcPrivate14_store (input index rev out : Str) : Stacks cvqcPrivate14_Stack
  | .input => input
  | .index => index
  | .reversed => rev
  | .output => out

private theorem cvqcPrivate14_input_update (input index rev out tail : Str) :
    Function.update (cvqcPrivate14_store input index rev out) .input tail = cvqcPrivate14_store tail index rev out := by
  funext k
  cases k <;> rfl

private theorem cvqcPrivate14_index_update (input index rev out tail : Str) :
    Function.update (cvqcPrivate14_store input index rev out) .index tail = cvqcPrivate14_store input tail rev out := by
  funext k
  cases k <;> rfl

private def cvqcPrivate14_readOne (index tail : Str) :
    cvqcPrivate14_Run (cfg .read (cvqcPrivate14_store (true :: tail) index [] [])) (cfg .read (cvqcPrivate14_store tail (true :: index) [] [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate14_program .read) none _) = _
  rw [cvqcPrivate14_program, stepAux_onPop]
  change some (stepAux (write [(.index, true)] (jump cvqcPrivate14_Label.read)) (some true)
    (Function.update (cvqcPrivate14_store (true :: tail) index [] []) .input tail)) = _
  rw [cvqcPrivate14_input_update]
  change some (stepAux (write [(.index, true)] (jump cvqcPrivate14_Label.read)) (some true) (cvqcPrivate14_store tail index [] [])) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> simp [cvqcPrivate14_store, deposit]

private def cvqcPrivate14_readLast (index tail : Str) :
    cvqcPrivate14_Run (cfg .read (cvqcPrivate14_store (false :: tail) index [] [])) (cfg .choose (cvqcPrivate14_store tail index [] [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate14_program .read) none _) = _
  rw [cvqcPrivate14_program, stepAux_onPop]
  change some (stepAux (jump cvqcPrivate14_Label.choose) (some false)
    (Function.update (cvqcPrivate14_store (false :: tail) index [] []) .input tail)) = _
  rw [cvqcPrivate14_input_update]
  change some (stepAux (jump cvqcPrivate14_Label.choose) (some false) (cvqcPrivate14_store tail index [] [])) = _
  rw [stepAux_jump]

private def cvqcPrivate14_readIndex (n : ℕ) (index tail : Str) :
    cvqcPrivate14_Run (cfg .read (cvqcPrivate14_store (encNat n ++ tail) index [] []))
      (cfg .choose (cvqcPrivate14_store tail (List.replicate n true ++ index) [] [])) (n + 1) := by
  induction n generalizing index with
  | zero => exact cvqcPrivate14_readLast index tail
  | succ n ih =>
    have h := thenRun (cvqcPrivate14_readOne index (encNat n ++ tail)) (ih (true :: index))
    have he : List.replicate n true ++ true :: index = List.replicate (n + 1) true ++ index := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simpa only [he, Nat.add_comm 1, encNat, List.replicate_succ, List.cons_append] using h

private def cvqcPrivate14_selectOne (index tail : Str) :
    cvqcPrivate14_Run (cfg .choose (cvqcPrivate14_store tail (true :: index) [] [])) (cfg (.field false) (cvqcPrivate14_store tail index [] [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate14_program .choose) none _) = _
  rw [cvqcPrivate14_program, stepAux_onPop]
  change some (stepAux (jump (cvqcPrivate14_Label.field false)) (some true)
    (Function.update (cvqcPrivate14_store tail (true :: index) [] []) .index index)) = _
  rw [cvqcPrivate14_index_update, stepAux_jump]

private def cvqcPrivate14_selectLast (tail : Str) :
    cvqcPrivate14_Run (cfg .choose (cvqcPrivate14_store tail [] [] [])) (cfg (.field true) (cvqcPrivate14_store tail [] [] [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate14_program .choose) none _) = _
  rw [cvqcPrivate14_program, stepAux_onPop]
  change some (stepAux (jump (cvqcPrivate14_Label.field true)) none (cvqcPrivate14_store tail [] [] [])) = _
  rw [stepAux_jump]

private def cvqcPrivate14_fieldBit (capture b : Bool) (index tail rev : Str) :
    cvqcPrivate14_Run (cfg (.field capture) (cvqcPrivate14_store (true :: b :: tail) index rev []))
      (cfg (.field capture) (cvqcPrivate14_store tail index (if capture then b :: rev else rev) [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate14_program (.field capture)) none _) = _
  rw [cvqcPrivate14_program, stepAux_onPop]
  change some (stepAux (onPop cvqcPrivate14_Stack.input (fun bit =>
    write (if capture then [(.reversed, bit)] else []) (jump (cvqcPrivate14_Label.field capture))) (jump .finish))
      (some true) (Function.update (cvqcPrivate14_store (true :: b :: tail) index rev []) .input (b :: tail))) = _
  rw [cvqcPrivate14_input_update, stepAux_onPop]
  change some (stepAux (write (if capture then [(.reversed, b)] else []) (jump (cvqcPrivate14_Label.field capture)))
    (some b) (Function.update (cvqcPrivate14_store (b :: tail) index rev []) .input tail)) = _
  rw [cvqcPrivate14_input_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> cases capture <;> simp [deposit, cvqcPrivate14_store]

private def cvqcPrivate14_fieldLast (capture : Bool) (index tail rev : Str) :
    cvqcPrivate14_Run (cfg (.field capture) (cvqcPrivate14_store (false :: tail) index rev []))
      (cfg (if capture then .clear else .choose) (cvqcPrivate14_store tail index rev [])) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate14_program (.field capture)) none _) = _
  rw [cvqcPrivate14_program, stepAux_onPop]
  change some (stepAux (jump (if capture then cvqcPrivate14_Label.clear else cvqcPrivate14_Label.choose)) (some false)
    (Function.update (cvqcPrivate14_store (false :: tail) index rev []) .input tail)) = _
  rw [cvqcPrivate14_input_update]
  change some (stepAux (jump (if capture then cvqcPrivate14_Label.clear else cvqcPrivate14_Label.choose)) (some false) (cvqcPrivate14_store tail index rev [])) = _
  rw [stepAux_jump]

private def cvqcPrivate14_scanField (capture : Bool) (index field suffix rev : Str) :
    cvqcPrivate14_Run (cfg (.field capture) (cvqcPrivate14_store (selfDelim field ++ suffix) index rev []))
      (cfg (if capture then .clear else .choose) (cvqcPrivate14_store suffix index
        (if capture then field.reverse ++ rev else rev) [])) (field.length + 1) := by
  induction field generalizing rev with
  | nil => simpa [selfDelim] using cvqcPrivate14_fieldLast capture index suffix rev
  | cons b field ih =>
    have h := thenRun (cvqcPrivate14_fieldBit capture b index (selfDelim field ++ suffix) rev) (ih _)
    change cvqcPrivate14_Run (cfg (.field capture) (cvqcPrivate14_store (true :: b :: selfDelim field ++ suffix) index rev [])) _ _
    cases capture <;> simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h

private theorem cvqcPrivate14_fieldLength (field : Str) : (selfDelim field).length = 2 * field.length + 1 := by
  induction field with
  | nil => rfl
  | cons b field ih =>
    change (true :: b :: selfDelim field).length = _
    simp only [List.length_cons, ih]
    omega

private def cvqcPrivate14_skipFields (before : List Str) (suffix : Str) :
    cvqcPrivate14_Run (cfg .choose (cvqcPrivate14_store (tup before ++ suffix) (List.replicate before.length true) [] []))
      (cfg .choose (cvqcPrivate14_store suffix [] [] [])) ((tup before).length + before.length) := by
  induction before with
  | nil => exact EvalsToInTime.refl _ _
  | cons first before ih =>
    let tail := tup before ++ suffix
    let rest := List.replicate before.length true
    have hOne := cvqcPrivate14_selectOne rest (selfDelim first ++ tail)
    have hField := cvqcPrivate14_scanField false rest first tail []
    have h := thenRun (thenRun hOne hField) ih
    have hLen : first.length + 1 ≤ (selfDelim first).length := by
      rw [cvqcPrivate14_fieldLength]
      omega
    apply weaken
    · simpa only [List.length_cons, List.replicate_succ, tup, List.flatMap_cons,
        List.append_assoc, tail, rest] using h
    · simp only [List.length_cons, tup, List.flatMap_cons, List.length_append]
      omega

private def cvqcPrivate14_final (out : Str) : cvqcPrivate14_Config := ⟨none, none, cvqcPrivate14_store [] [] [] out⟩

private def cvqcPrivate14_finishRun (data rev : Str) :
    cvqcPrivate14_Run (cfg .clear (cvqcPrivate14_store data [] rev [])) (cvqcPrivate14_final rev.reverse) ((data.length + 1) + (rev.length + 1)) := by
  let S := cvqcPrivate14_store data [] rev []
  let T := cvqcPrivate14_store [] [] rev []
  have hClear := discardExecution cvqcPrivate14_program cvqcPrivate14_Stack.input cvqcPrivate14_Label.clear (jump .finish) rfl S
  rw [show Function.update S .input [] = T from cvqcPrivate14_input_update _ _ _ _ _, stepAux_jump] at hClear
  have hOut := transferExecution cvqcPrivate14_program cvqcPrivate14_Stack.reversed cvqcPrivate14_Stack.output cvqcPrivate14_Label.finish .halt rfl (by decide) T
  have hStore : Function.update (Function.update T .reversed []) .output
      ((T .reversed).reverse ++ T .output) = cvqcPrivate14_store [] [] [] rev.reverse := by
    funext k
    cases k <;> simp [T, cvqcPrivate14_store]
  rw [hStore] at hOut
  exact thenRun hClear hOut

private def cvqcPrivate14_indexedRun (before : List Str) (field tail : Str) :
    let input := encNat before.length ++ (tup before ++ selfDelim field ++ tail)
    cvqcPrivate14_Run (cfg .read (cvqcPrivate14_store input [] [] [])) (cvqcPrivate14_final field) (4 * (input.length + 1)) := by
  let fields := tup before ++ (selfDelim field ++ tail)
  have hIdx := cvqcPrivate14_readIndex before.length [] fields
  simp only [List.append_nil] at hIdx
  have hSkip := cvqcPrivate14_skipFields before (selfDelim field ++ tail)
  have hChoose := cvqcPrivate14_selectLast (selfDelim field ++ tail)
  have hField := cvqcPrivate14_scanField true [] field tail []
  simp only [if_true, List.append_nil] at hField
  have h := thenRun (thenRun (thenRun (thenRun hIdx hSkip) hChoose) hField) (cvqcPrivate14_finishRun tail field.reverse)
  rw [List.reverse_reverse] at h
  apply weaken
  · simpa only [fields, List.append_assoc] using h
  · simp only [List.length_append, List.length_reverse, cvqcPrivate14_fieldLength]
    have hHeader : (encNat before.length).length = before.length + 1 := by simp [encNat]
    rw [hHeader]
    omega

private theorem cvqcPrivate14_polytime_of_runs {I : Type} (start : cvqcPrivate14_Label) (inp out : I → Str)
    (runs : ∀ p, cvqcPrivate14_Run (cfg start (cvqcPrivate14_store (inp p) [] [] [])) (cvqcPrivate14_final (out p)) (4 * ((inp p).length + 1))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ p, f (inp p) = out p := by
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 4) ^ 2, ∃ cf : cvqcPrivate14_Config,
        (flip bind (TM2.step cvqcPrivate14_program))^[t + 1] (some (cfg start (cvqcPrivate14_store (inp p) [] [] []))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 4 * (L + 1) ≤ (L + 4) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (runs p) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have hEval := h.evals_in_steps
      rw [hz] at hEval
      have hConfig := Option.some.inj hEval
      cases congrArg Cfg.l hConfig
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have hEval := h.evals_in_steps
    rw [ht] at hEval
    exact ⟨t, by change t ≤ (L + 4) ^ 2; have := h.steps_le_m; omega,
      cvqcPrivate14_final (out p), hEval, rfl, rfl⟩
  exact QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate14_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate14_program start
    4 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate14_Stack => ([] : Str)) .input (inp p) =
          cvqcPrivate14_store (inp p) [] [] [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock p)

/-- Select any position in the unbounded verifier transcript. The prefix encodes
the position in unary, and the machine uses one stack entry per preceding field. -/
theorem extractFieldWithIndex_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (before : List Str) (field tail : Str),
        f (encNat before.length ++ (tup before ++ selfDelim field ++ tail)) = field := by
  let I := List Str × Str × Str
  let inp (p : I) := encNat p.1.length ++ (tup p.1 ++ selfDelim p.2.1 ++ p.2.2)
  let out (p : I) := p.2.1
  obtain ⟨f, hf, h⟩ := cvqcPrivate14_polytime_of_runs .read inp out (fun p => cvqcPrivate14_indexedRun p.1 p.2.1 p.2.2)
  exact ⟨f, hf, fun before field tail => h (before, field, tail)⟩

private def cvqcPrivate14_countBit (second b : Bool) (tail out : Str) :
    cvqcPrivate14_Run (cfg (.countPair second) (cvqcPrivate14_store (true :: b :: tail) [] [] out))
      (cfg (.countPair second) (cvqcPrivate14_store tail [] [] out)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate14_program (.countPair second)) none _) = _
  rw [cvqcPrivate14_program, stepAux_onPop]
  change some (stepAux (onPop cvqcPrivate14_Stack.input (fun _ => jump (cvqcPrivate14_Label.countPair second)) .halt) (some true)
    (Function.update (cvqcPrivate14_store (true :: b :: tail) [] [] out) .input (b :: tail))) = _
  rw [cvqcPrivate14_input_update, stepAux_onPop]
  change some (stepAux (jump (cvqcPrivate14_Label.countPair second)) (some b)
    (Function.update (cvqcPrivate14_store (b :: tail) [] [] out) .input tail)) = _
  rw [cvqcPrivate14_input_update, stepAux_jump]

private def cvqcPrivate14_countDelimiter (second : Bool) (tail out : Str) :
    cvqcPrivate14_Run (cfg (.countPair second) (cvqcPrivate14_store (false :: tail) [] [] out))
      (cfg (.countPair (!second)) (cvqcPrivate14_store tail [] [] (if second then true :: out else out))) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate14_program (.countPair second)) none _) = _
  rw [cvqcPrivate14_program, stepAux_onPop]
  change some (stepAux (write (if second then [(.output, true)] else []) (jump (cvqcPrivate14_Label.countPair (!second))))
    (some false) (Function.update (cvqcPrivate14_store (false :: tail) [] [] out) .input tail)) = _
  rw [cvqcPrivate14_input_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> cases second <;> simp [cvqcPrivate14_store, deposit]

private def cvqcPrivate14_countField (second : Bool) (field tail out : Str) :
    cvqcPrivate14_Run (cfg (.countPair second) (cvqcPrivate14_store (selfDelim field ++ tail) [] [] out))
      (cfg (.countPair (!second)) (cvqcPrivate14_store tail [] [] (if second then true :: out else out))) (field.length + 1) := by
  induction field with
  | nil => exact cvqcPrivate14_countDelimiter second tail out
  | cons b field ih =>
    change cvqcPrivate14_Run (cfg (.countPair second) (cvqcPrivate14_store (true :: b :: selfDelim field ++ tail) [] [] out)) _ _
    simpa only [List.length_cons, List.cons_append, Nat.add_comm 1] using
      thenRun (cvqcPrivate14_countBit second b (selfDelim field ++ tail) out) ih

private def cvqcPrivate14_countPairs (pairs : List (Str × Str)) (out : Str) :
    let fields := tup (pairs.flatMap fun p => [p.1, p.2])
    cvqcPrivate14_Run (cfg (.countPair false) (cvqcPrivate14_store fields [] [] out)) (cvqcPrivate14_final (unary pairs.length ++ out)) (fields.length + 1) := by
  induction pairs generalizing out with
  | nil =>
    apply oneStep
    change some (stepAux (cvqcPrivate14_program (.countPair false)) none (cvqcPrivate14_store [] [] [] out)) = some (cvqcPrivate14_final out)
    rw [cvqcPrivate14_program, stepAux_onPop]
    rfl
  | cons p pairs ih =>
    let rest := tup (pairs.flatMap fun p => [p.1, p.2])
    have hFirst := cvqcPrivate14_countField false p.1 (selfDelim p.2 ++ rest) out
    have hSecond := cvqcPrivate14_countField true p.2 rest out
    have h := thenRun (thenRun hFirst hSecond) (ih (true :: out))
    apply weaken
    · have hOut : unary pairs.length ++ true :: out = unary (pairs.length + 1) ++ out := by
        rw [unary, unary, List.replicate_succ', List.append_assoc]
        rfl
      simpa only [rest, tup, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        List.append_assoc, List.length_cons, ← hOut] using h
    · simp only [tup, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        List.length_append, cvqcPrivate14_fieldLength]
      omega

/-- Count all complete message/reply pairs in the self-delimited encoding. -/
theorem countTuplePairs_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ pairs : List (Str × Str),
      f (tup (pairs.flatMap fun p => [p.1, p.2])) = unary pairs.length := by
  apply cvqcPrivate14_polytime_of_runs (.countPair false)
    (fun pairs : List (Str × Str) => tup (pairs.flatMap fun p => [p.1, p.2])) (fun pairs => unary pairs.length)
  intro pairs
  have h := cvqcPrivate14_countPairs pairs []
  simp only [List.append_nil] at h
  exact weaken h (by omega)

end QSampVerif.TranscriptFieldSelector

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TupleSharedHeader


set_option autoImplicit false

namespace QSampVerif.TupleSharedHeader

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

private def cvqcPrivate15_pad (w : Str) : Str := w.flatMap (fun b => [true, b])

private theorem cvqcPrivate15_pad_length (w : Str) : (cvqcPrivate15_pad w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [cvqcPrivate15_pad, List.flatMap_cons] at ih ⊢; omega

private theorem cvqcPrivate15_selfDelim_length (w : Str) : (selfDelim w).length = 2 * w.length + 1 := by
  change (cvqcPrivate15_pad w ++ [false]).length = _
  simp [cvqcPrivate15_pad_length]

private inductive cvqcPrivate15_Stack where
  | input | header | scratch | reversed | output
  deriving DecidableEq

private instance cvqcPrivate15_instFintypeStack : Fintype cvqcPrivate15_Stack where
  elems := {.input, .header, .scratch, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate15_Label where
  | read (header : Bool) | storeHeader | next | copyHeader | restoreHeader | clearHeader | finish
  deriving DecidableEq, Fintype

private def cvqcPrivate15_buffer (header : Bool) : cvqcPrivate15_Stack := if header then .scratch else .reversed

private def cvqcPrivate15_closeField (header : Bool) : Str := if header then [true, false] else [true, false, false]

private def cvqcPrivate15_doneReading (header : Bool) : cvqcPrivate15_Label := if header then .storeHeader else .next

private def cvqcPrivate15_writeBytes (destination : cvqcPrivate15_Stack) (bytes : Str) : List (cvqcPrivate15_Stack × Bool) :=
  bytes.map fun b => (destination, b)

private def cvqcPrivate15_copyHeaderWrites (b : Bool) : List (cvqcPrivate15_Stack × Bool) := [(.scratch, b), (.reversed, b)]

private def cvqcPrivate15_program : cvqcPrivate15_Label → Stmt cvqcPrivate15_Stack cvqcPrivate15_Label
  | .read header => onPop .input (fun tag => if tag then onPop .input
      (fun b => write (cvqcPrivate15_writeBytes (cvqcPrivate15_buffer header) [true, true, true, b]) (jump (.read header))) .halt
      else write (cvqcPrivate15_writeBytes (cvqcPrivate15_buffer header) (cvqcPrivate15_closeField header)) (jump (cvqcPrivate15_doneReading header))) .halt
  | .storeHeader => sweep .scratch (fun b => [(.header, b)]) .storeHeader (jump .next)
  | .next => onPop .input (fun b => write [(.input, b)] (jump .copyHeader)) (jump .clearHeader)
  | .copyHeader => sweep .header cvqcPrivate15_copyHeaderWrites .copyHeader (jump .restoreHeader)
  | .restoreHeader => sweep .scratch (fun b => [(.header, b)]) .restoreHeader (jump (.read false))
  | .clearHeader => sweep .header (fun _ => []) .clearHeader (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate15_Config := Cfg cvqcPrivate15_Stack cvqcPrivate15_Label
private abbrev cvqcPrivate15_Run (a b : cvqcPrivate15_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate15_program) a (some b) t

private structure cvqcPrivate15_Registers where
  inp : Str := []
  hdr : Str := []
  tmp : Str := []
  rev : Str := []
  out : Str := []

private def cvqcPrivate15_Registers.cvqcPrivate15_store (r : cvqcPrivate15_Registers) : Stacks cvqcPrivate15_Stack
  | .input => r.inp
  | .header => r.hdr
  | .scratch => r.tmp
  | .reversed => r.rev
  | .output => r.out

private theorem cvqcPrivate15_input_update (R : cvqcPrivate15_Registers) (inp : Str) :
    Function.update R.cvqcPrivate15_store .input inp = {R with inp := inp}.cvqcPrivate15_store := by
  funext k
  cases k <;> rfl

private def cvqcPrivate15_keep (R : cvqcPrivate15_Registers) (header : Bool) (bytes : Str) : cvqcPrivate15_Registers :=
  if header then {R with tmp := bytes.reverse ++ R.tmp} else {R with rev := bytes.reverse ++ R.rev}

private theorem cvqcPrivate15_deposit_bytes (R : cvqcPrivate15_Registers) (header : Bool) (bytes : Str) :
    deposit (cvqcPrivate15_writeBytes (cvqcPrivate15_buffer header) bytes) R.cvqcPrivate15_store = (cvqcPrivate15_keep R header bytes).cvqcPrivate15_store := by
  funext k
  rw [deposit_apply]
  cases header <;> cases k <;> simp [cvqcPrivate15_writeBytes, cvqcPrivate15_buffer, cvqcPrivate15_keep, cvqcPrivate15_Registers.cvqcPrivate15_store, List.filterMap_map]

private theorem cvqcPrivate15_keep_append (R : cvqcPrivate15_Registers) (header : Bool) (a b : Str) :
    cvqcPrivate15_keep (cvqcPrivate15_keep R header a) header b = cvqcPrivate15_keep R header (a ++ b) := by
  cases header <;> simp [cvqcPrivate15_keep, List.reverse_append, List.append_assoc]

private theorem cvqcPrivate15_keep_input (R : cvqcPrivate15_Registers) (header : Bool) (bytes inp : Str) :
    {(cvqcPrivate15_keep R header bytes) with inp := inp} = cvqcPrivate15_keep {R with inp := inp} header bytes := by
  cases header <;> rfl

private def cvqcPrivate15_readBytes (header : Bool) (field : Str) : Str :=
  cvqcPrivate15_pad (selfDelim field) ++ if header then [] else [false]

private theorem cvqcPrivate15_readBytes_nil (header : Bool) : cvqcPrivate15_readBytes header [] = cvqcPrivate15_closeField header := by cases header <;> rfl

private theorem cvqcPrivate15_readBytes_cons (header b : Bool) (w : Str) :
    cvqcPrivate15_readBytes header (b :: w) = [true, true, true, b] ++ cvqcPrivate15_readBytes header w := rfl

private def cvqcPrivate15_readRun (header : Bool) (field : Str) (R : cvqcPrivate15_Registers) :
    cvqcPrivate15_Run (cfg (.read header) {R with inp := selfDelim field ++ R.inp}.cvqcPrivate15_store)
      (cfg (cvqcPrivate15_doneReading header) (cvqcPrivate15_keep R header (cvqcPrivate15_readBytes header field)).cvqcPrivate15_store) (field.length + 1) := by
  induction field generalizing R with
  | nil =>
    apply oneStep
    change some (stepAux (cvqcPrivate15_program (.read header)) none {R with inp := false :: R.inp}.cvqcPrivate15_store) = _
    rw [cvqcPrivate15_program, stepAux_onPop]
    change some (stepAux (write (cvqcPrivate15_writeBytes (cvqcPrivate15_buffer header) (cvqcPrivate15_closeField header)) (jump (cvqcPrivate15_doneReading header)))
      (some false) (Function.update {R with inp := false :: R.inp}.cvqcPrivate15_store .input R.inp)) = _
    rw [cvqcPrivate15_input_update, stepAux_write, stepAux_jump, cvqcPrivate15_readBytes_nil, cvqcPrivate15_deposit_bytes]
  | cons b field ih =>
    let S := cvqcPrivate15_keep R header [true, true, true, b]
    have hStep : cvqcPrivate15_Run (cfg (.read header) {R with inp := selfDelim (b :: field) ++ R.inp}.cvqcPrivate15_store)
        (cfg (.read header) {S with inp := selfDelim field ++ R.inp}.cvqcPrivate15_store) 1 := by
      let rest := selfDelim field ++ R.inp
      apply oneStep
      change some (stepAux (cvqcPrivate15_program (.read header)) none {R with inp := true :: b :: rest}.cvqcPrivate15_store) = _
      rw [cvqcPrivate15_program, stepAux_onPop]
      change some (stepAux (onPop cvqcPrivate15_Stack.input (fun b => write (cvqcPrivate15_writeBytes (cvqcPrivate15_buffer header)
        [true, true, true, b]) (jump (cvqcPrivate15_Label.read header))) .halt) (some true)
          (Function.update {R with inp := true :: b :: rest}.cvqcPrivate15_store .input (b :: rest))) = _
      rw [cvqcPrivate15_input_update, stepAux_onPop]
      change some (stepAux (write (cvqcPrivate15_writeBytes (cvqcPrivate15_buffer header) [true, true, true, b]) (jump (cvqcPrivate15_Label.read header)))
        (some b) (Function.update {R with inp := b :: rest}.cvqcPrivate15_store .input rest)) = _
      rw [cvqcPrivate15_input_update, stepAux_write, stepAux_jump, cvqcPrivate15_deposit_bytes, cvqcPrivate15_keep_input]
    have hRest := ih S
    have hInp : S.inp = R.inp := by cases header <;> rfl
    rw [hInp] at hRest
    have h := thenRun hStep hRest
    simp only [S, cvqcPrivate15_keep_append, ← cvqcPrivate15_readBytes_cons] at h
    simpa only [List.length_cons, Nat.add_comm 1] using h

private def cvqcPrivate15_restoreRun (again done : cvqcPrivate15_Label) (R : cvqcPrivate15_Registers)
    (hProg : cvqcPrivate15_program again = sweep .scratch (fun b => [(.header, b)]) again (jump done)) :
    cvqcPrivate15_Run (cfg again R.cvqcPrivate15_store) (cfg done {R with tmp := [], hdr := R.tmp.reverse ++ R.hdr}.cvqcPrivate15_store)
      (R.tmp.length + 1) := by
  have h := transferExecution cvqcPrivate15_program cvqcPrivate15_Stack.scratch .header again (jump done) hProg (by decide) R.cvqcPrivate15_store
  rw [stepAux_jump] at h
  have hStore : Function.update (Function.update R.cvqcPrivate15_store .scratch []) cvqcPrivate15_Stack.header
      ((R.cvqcPrivate15_store .scratch).reverse ++ R.cvqcPrivate15_store .header) = {R with tmp := [], hdr := R.tmp.reverse ++ R.hdr}.cvqcPrivate15_store := by
    funext k
    cases k <;> rfl
  rwa [hStore] at h

private def cvqcPrivate15_copyRun (R : cvqcPrivate15_Registers) (hTmp : R.tmp = []) :
    cvqcPrivate15_Run (cfg .copyHeader R.cvqcPrivate15_store)
      (cfg (.read false) {R with rev := R.hdr.reverse ++ R.rev}.cvqcPrivate15_store) (2 * (R.hdr.length + 1)) := by
  let S := {R with hdr := [], tmp := R.hdr.reverse, rev := R.hdr.reverse ++ R.rev}
  have h := sweepExecution cvqcPrivate15_program cvqcPrivate15_Stack.header cvqcPrivate15_copyHeaderWrites .copyHeader (jump .restoreHeader) rfl
    (by intro b p hp; simp [cvqcPrivate15_copyHeaderWrites] at hp; rcases hp with rfl | rfl <;> simp) R.cvqcPrivate15_store
  rw [stepAux_jump] at h
  have hStore : deposit ((R.cvqcPrivate15_store .header).flatMap cvqcPrivate15_copyHeaderWrites)
      (Function.update R.cvqcPrivate15_store .header []) = S.cvqcPrivate15_store := by
    funext k
    rw [deposit_apply]
    cases k <;> simp [cvqcPrivate15_Registers.cvqcPrivate15_store, S, cvqcPrivate15_copyHeaderWrites, List.filterMap_flatMap, hTmp]
  rw [hStore] at h
  have hRestore := cvqcPrivate15_restoreRun .restoreHeader (.read false) S rfl
  have hResult : {S with tmp := [], hdr := S.tmp.reverse ++ S.hdr} = {R with rev := R.hdr.reverse ++ R.rev} := by
    simp [S, hTmp]
  rw [hResult] at hRestore
  simpa [S, cvqcPrivate15_Registers.cvqcPrivate15_store, two_mul] using thenRun h hRestore

private def cvqcPrivate15_nextRun (b : Bool) (tail : Str) (R : cvqcPrivate15_Registers) :
    cvqcPrivate15_Run (cfg .next {R with inp := b :: tail}.cvqcPrivate15_store) (cfg .copyHeader {R with inp := b :: tail}.cvqcPrivate15_store) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate15_program .next) none _) = _
  rw [cvqcPrivate15_program, stepAux_onPop]
  change some (stepAux (write [(cvqcPrivate15_Stack.input, b)] (jump cvqcPrivate15_Label.copyHeader)) (some b)
    (Function.update {R with inp := b :: tail}.cvqcPrivate15_store .input tail)) = _
  rw [cvqcPrivate15_input_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def cvqcPrivate15_live (input hdr rev : Str) : cvqcPrivate15_Registers := {inp := input, hdr := hdr, rev := rev}

private def cvqcPrivate15_makeHeader (h : Str) := cvqcPrivate15_pad (selfDelim h)

private def cvqcPrivate15_pairedField (h field : Str) := tup [h, field]

private theorem cvqcPrivate15_packed_pair (h field : Str) :
    selfDelim (cvqcPrivate15_pairedField h field) = cvqcPrivate15_makeHeader h ++ cvqcPrivate15_readBytes false field := by
  simp [cvqcPrivate15_pairedField, cvqcPrivate15_makeHeader, cvqcPrivate15_readBytes, selfDelim, tup, cvqcPrivate15_pad, List.flatMap_append, List.append_assoc]

private def cvqcPrivate15_beginRun (header input : Str) :
    cvqcPrivate15_Run (cfg (.read true) (cvqcPrivate15_live (selfDelim header ++ input) [] []).cvqcPrivate15_store)
      (cfg .next (cvqcPrivate15_live input (cvqcPrivate15_makeHeader header) []).cvqcPrivate15_store)
      (header.length + 1 + ((cvqcPrivate15_makeHeader header).length + 1)) := by
  let R := cvqcPrivate15_live input [] []
  have h := cvqcPrivate15_readRun true header R
  have hRead : cvqcPrivate15_keep R true (cvqcPrivate15_readBytes true header) = { R with tmp := (cvqcPrivate15_makeHeader header).reverse } := by
    simp [cvqcPrivate15_keep, R, cvqcPrivate15_live, cvqcPrivate15_readBytes, cvqcPrivate15_makeHeader]
  rw [hRead] at h
  have h2 := cvqcPrivate15_restoreRun .storeHeader .next {R with tmp := (cvqcPrivate15_makeHeader header).reverse} rfl
  simpa [R, cvqcPrivate15_live] using thenRun h h2

private def cvqcPrivate15_fieldRun (header field input rev : Str) :
    cvqcPrivate15_Run (cfg .next (cvqcPrivate15_live (selfDelim field ++ input) (cvqcPrivate15_makeHeader header) rev).cvqcPrivate15_store)
      (cfg .next (cvqcPrivate15_live input (cvqcPrivate15_makeHeader header) ((selfDelim (cvqcPrivate15_pairedField header field)).reverse ++ rev)).cvqcPrivate15_store)
      (1 + 2 * ((cvqcPrivate15_makeHeader header).length + 1) + (field.length + 1)) := by
  let R := cvqcPrivate15_live (selfDelim field ++ input) (cvqcPrivate15_makeHeader header) rev
  have hNext : cvqcPrivate15_Run (cfg .next R.cvqcPrivate15_store) (cfg .copyHeader R.cvqcPrivate15_store) 1 := by
    cases field with
    | nil => exact cvqcPrivate15_nextRun false input R
    | cons b field => exact cvqcPrivate15_nextRun true (b :: selfDelim field ++ input) R
  have hCopy := cvqcPrivate15_copyRun R rfl
  let S := cvqcPrivate15_live input (cvqcPrivate15_makeHeader header) ((cvqcPrivate15_makeHeader header).reverse ++ rev)
  have hRead := cvqcPrivate15_readRun false field S
  have h := thenRun (thenRun hNext hCopy) hRead
  simpa [R, S, cvqcPrivate15_live, cvqcPrivate15_doneReading, cvqcPrivate15_keep, cvqcPrivate15_packed_pair, List.reverse_append, List.append_assoc] using h

private def cvqcPrivate15_fieldsRun (header : Str) (fields : List Str) (rev : Str) (L : ℕ)
    (hHeader : (cvqcPrivate15_makeHeader header).length ≤ 2 * L) (hSizes : ∀ f ∈ fields, f.length ≤ L) :
    cvqcPrivate15_Run (cfg .next (cvqcPrivate15_live (tup fields) (cvqcPrivate15_makeHeader header) rev).cvqcPrivate15_store)
      (cfg .next (cvqcPrivate15_live [] (cvqcPrivate15_makeHeader header) ((tup (fields.map (cvqcPrivate15_pairedField header))).reverse ++ rev)).cvqcPrivate15_store)
      (fields.length * (6 * (L + 1))) := by
  induction fields generalizing rev with
  | nil =>
    simp only [tup, List.map_nil, List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | cons f fs ih =>
    have hFirst := cvqcPrivate15_fieldRun header f (tup fs) rev
    have hRest := ih ((selfDelim (cvqcPrivate15_pairedField header f)).reverse ++ rev) (fun g hg => hSizes g (List.mem_cons_of_mem _ hg))
    have h := thenRun hFirst hRest
    have hBound : 1 + 2 * ((cvqcPrivate15_makeHeader header).length + 1) + (f.length + 1) ≤ 6 * (L + 1) := by
      have := hSizes f List.mem_cons_self
      omega
    simp only [tup, List.map_cons, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (fs.length * (6 * (L + 1)))]
    exact weaken h (Nat.add_le_add_right hBound _)

private def cvqcPrivate15_final (out : Str) : cvqcPrivate15_Config := ⟨none, none, ({out := out} : cvqcPrivate15_Registers).cvqcPrivate15_store⟩

private def cvqcPrivate15_finishRun (hdr out : Str) :
    cvqcPrivate15_Run (cfg .next (cvqcPrivate15_live [] hdr out.reverse).cvqcPrivate15_store) (cvqcPrivate15_final out)
      (1 + (hdr.length + 1) + (out.length + 1)) := by
  let R := cvqcPrivate15_live [] hdr out.reverse
  let S := {R with hdr := []}
  have hStart : cvqcPrivate15_Run (cfg .next R.cvqcPrivate15_store) (cfg .clearHeader R.cvqcPrivate15_store) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate15_program .next) none _) = _
    rw [cvqcPrivate15_program, stepAux_onPop]
    rfl
  have hClear := discardExecution cvqcPrivate15_program cvqcPrivate15_Stack.header .clearHeader (jump .finish) rfl R.cvqcPrivate15_store
  have hEnd := transferExecution cvqcPrivate15_program cvqcPrivate15_Stack.reversed .output .finish .halt rfl (by decide) S.cvqcPrivate15_store
  have hClearStore : Function.update R.cvqcPrivate15_store .header [] = S.cvqcPrivate15_store := by funext k; cases k <;> rfl
  have hOutput : Function.update (Function.update S.cvqcPrivate15_store .reversed []) cvqcPrivate15_Stack.output
      ((S.cvqcPrivate15_store .reversed).reverse ++ S.cvqcPrivate15_store .output) = ({out := out} : cvqcPrivate15_Registers).cvqcPrivate15_store := by
    funext k
    cases k <;> simp [S, R, cvqcPrivate15_live, cvqcPrivate15_Registers.cvqcPrivate15_store]
  rw [hClearStore, stepAux_jump] at hClear
  rw [hOutput] at hEnd
  simpa [R, S, cvqcPrivate15_live, cvqcPrivate15_Registers.cvqcPrivate15_store, cvqcPrivate15_final] using thenRun (thenRun hStart hClear) hEnd

private theorem cvqcPrivate15_field_length_bound (fields : List Str) : fields.length ≤ (tup fields).length ∧
    ∀ f ∈ fields, f.length ≤ (tup fields).length := by
  induction fields with
  | nil => simp [tup]
  | cons f fs ih =>
    have hL : (tup (f :: fs)).length = 2 * f.length + 1 + (tup fs).length := by
      simp [tup, cvqcPrivate15_selfDelim_length]
    constructor
    · rw [hL, List.length_cons]
      have := ih.1
      omega
    · intro g hg
      rw [hL]
      rcases List.mem_cons.mp hg with rfl | hg
      · omega
      · have := ih.2 g hg
        omega

private theorem cvqcPrivate15_output_length_bound (header : Str) (fields : List Str) (L : ℕ)
    (hHdr : header.length ≤ L) (hFields : ∀ f ∈ fields, f.length ≤ L) :
    (tup (fields.map (cvqcPrivate15_pairedField header))).length ≤ fields.length * (9 * (L + 1)) := by
  induction fields with
  | nil => simp [tup]
  | cons f fs ih =>
    have hOne : (selfDelim (cvqcPrivate15_pairedField header f)).length ≤ 9 * (L + 1) := by
      have := hFields f List.mem_cons_self
      simp [cvqcPrivate15_pairedField, tup, cvqcPrivate15_selfDelim_length]
      omega
    have hTail := ih (fun g hg => hFields g (List.mem_cons_of_mem _ hg))
    simp only [tup, List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul] at *
    omega

private def cvqcPrivate15_allRun (header : Str) (fields : List Str) :
    let input := selfDelim header ++ tup fields
    let out := tup (fields.map (cvqcPrivate15_pairedField header))
    cvqcPrivate15_Run (cfg (.read true) (cvqcPrivate15_live input [] []).cvqcPrivate15_store) (cvqcPrivate15_final out) (30 * (input.length + 1) ^ 2) := by
  let input := selfDelim header ++ tup fields
  let L := input.length
  let out := tup (fields.map (cvqcPrivate15_pairedField header))
  have hL : L = (selfDelim header).length + (tup fields).length := List.length_append
  have hHdr : header.length ≤ L := by rw [hL, cvqcPrivate15_selfDelim_length]; omega
  have hHead : (cvqcPrivate15_makeHeader header).length ≤ 2 * L := by simp only [cvqcPrivate15_makeHeader, cvqcPrivate15_pad_length, hL]; omega
  obtain ⟨hCount, hSizes⟩ := cvqcPrivate15_field_length_bound fields
  have hFields : ∀ f ∈ fields, f.length ≤ L := by
    intro f hf
    have := hSizes f hf
    omega
  have hLen : fields.length ≤ L := by omega
  have hRows := cvqcPrivate15_fieldsRun header fields [] L hHead hFields
  rw [List.append_nil] at hRows
  have hRun := thenRun (thenRun (cvqcPrivate15_beginRun header (tup fields)) hRows) (cvqcPrivate15_finishRun (cvqcPrivate15_makeHeader header) out)
  have hSize := (cvqcPrivate15_output_length_bound header fields L hHdr hFields).trans (Nat.mul_le_mul_right _ hLen)
  have hRecordTime := Nat.mul_le_mul_right (6 * (L + 1)) hLen
  change cvqcPrivate15_Run (cfg (.read true) (cvqcPrivate15_live input [] []).cvqcPrivate15_store) (cvqcPrivate15_final out) (30 * (L + 1) ^ 2)
  apply weaken hRun
  nlinarith only [hHdr, hHead, hSize, hRecordTime]

/-- Copy one framed header into each input record in order. The result is a framed
list of two-field tuples, ready for a polynomial-time record mapper. -/
theorem prependHeader_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (header : Str) (fields : List Str),
      f (selfDelim header ++ tup fields) = tup (fields.map (fun field => tup [header, field])) := by
  let I := Str × List Str
  let inp (p : I) := selfDelim p.1 ++ tup p.2
  let out (p : I) := tup (p.2.map (cvqcPrivate15_pairedField p.1))
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 30) ^ 3, ∃ cf : cvqcPrivate15_Config,
        (flip bind (TM2.step cvqcPrivate15_program))^[t + 1] (some (cfg (.read true) (cvqcPrivate15_live (inp p) [] []).cvqcPrivate15_store)) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 30 * (L + 1) ^ 2 ≤ (L + 30) ^ 3 := by
      rw [pow_succ' (L + 30) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    let h := weaken (cvqcPrivate15_allRun p.1 p.2) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp p).length + 30) ^ 3 := h.steps_le_m
    exact ⟨t, by omega, cvqcPrivate15_final (out p), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate15_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate15_program (.read true)
    30 3 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate15_Stack => ([] : Str)) .input (inp p) = (cvqcPrivate15_live (inp p) [] []).cvqcPrivate15_store := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun header fields => hs ⟨header, fields⟩⟩

end QSampVerif.TupleSharedHeader

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeForgottenReport


set_option autoImplicit false

namespace QSampVerif.NativeForgottenReport

open QAlgorithms QAlgorithms.Complexity

def dataWire (n w : ℕ) : Fin n ↪ Fin (n + w) := Fin.castAddEmb w

def reportWire (n w : ℕ) : Fin w ↪ Fin (n + w) := Fin.natAddEmb n

private theorem cvqcPrivate16_disjointWires (n w : ℕ) (i : Fin n) (j : Fin w) :
    dataWire n w i ≠ reportWire n w j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = n + j.val at hv
  have := i.isLt
  omega

private def cvqcPrivate16_copyLayout {n : ℕ} (out : List (Fin n)) :
    NativeWireGather.Layout (n + out.length) n out.length where
  input := dataWire n out.length
  output := reportWire n out.length
  disjoint := cvqcPrivate16_disjointWires n out.length
  route := fun i => some (out.get i)

/-- Coherently record the measured bits on fresh wires. The later circuit
will leave these wires alone, so ignoring them implements outcome forgetting. -/
def copyReport {n : ℕ} (out : List (Fin n)) : Layered (n + out.length) :=
  NativeWireGather.circuit (cvqcPrivate16_copyLayout out)

theorem copyReport_gate_count {n : ℕ} (out : List (Fin n)) : numInstr (copyReport out) ≤ out.length :=
  NativeWireGather.circuit_numInstr_le _

def freshReport {n : ℕ} (out : List (Fin n)) (ψ : QState n) : QState (n + out.length) :=
  fun x => if ∀ i : Fin out.length, x (reportWire n out.length i) = false then
    ψ (x ∘ dataWire n out.length) else 0

private theorem cvqcPrivate16_copyReport_run {n : ℕ} (out : List (Fin n)) (ψ : QState n) (x : Qubits (n + out.length)) :
    runLayered (copyReport out) (freshReport out ψ) x =
      project out (x ∘ reportWire n out.length) ψ (x ∘ dataWire n out.length) := by
  let L := cvqcPrivate16_copyLayout out
  rw [copyReport, NativeWireGather.run_circuit]
  have hData : NativeWireGather.gatherBasis L x ∘ dataWire n out.length = x ∘ dataWire n out.length := by
    funext i
    exact NativeWireGather.gatherBasis_input L x i
  have hRecord (j : Fin out.length) :
      NativeWireGather.gatherBasis L x (reportWire n out.length j) =
        xor (x (reportWire n out.length j)) (x (dataWire n out.length (out.get j))) :=
    NativeWireGather.gatherBasis_output L x j
  change (if ∀ j : Fin out.length, NativeWireGather.gatherBasis L x (reportWire n out.length j) = false then
      ψ (NativeWireGather.gatherBasis L x ∘ dataWire n out.length) else 0) =
    (if ∀ j : Fin out.length, x (dataWire n out.length (out.get j)) = x (reportWire n out.length j) then
      ψ (x ∘ dataWire n out.length) else 0)
  have eq (a b : Bool) : xor a b = false ↔ b = a := by cases a <;> cases b <;> decide
  simp only [hData, hRecord, eq]

/-- Coherent copy followed by a circuit on the original data wires. -/
def runWithForgottenReport {n : ℕ} (out : List (Fin n)) (c : Layered n) : Layered (n + out.length) :=
  copyReport out ++ Steane.embedCircuit (dataWire n out.length) c

theorem runWithForgottenReport_fiber {n : ℕ} (out : List (Fin n)) (c : Layered n) (ψ : QState n)
    (x : Qubits (n + out.length)) :
    runLayered (runWithForgottenReport out c) (freshReport out ψ) x =
      runLayered c (project out (x ∘ reportWire n out.length) ψ) (x ∘ dataWire n out.length) := by
  have hAppend (u v : Layered (n + out.length)) (φ : QState (n + out.length)) :
      runLayered (u ++ v) φ = runLayered v (runLayered u φ) := List.foldl_append
  rw [runWithForgottenReport, hAppend, Steane.runEmbedded_apply]
  congr 2
  funext y
  rw [cvqcPrivate16_copyReport_run]
  have hData : Steane.replaceBits (dataWire n out.length) x y ∘ dataWire n out.length = y := by
    funext i
    exact Steane.replaceBits_inside _ _ _ _
  have hReport :
      Steane.replaceBits (dataWire n out.length) x y ∘ reportWire n out.length =
        x ∘ reportWire n out.length := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, h⟩ => cvqcPrivate16_disjointWires n out.length i j h)
  rw [hData, hReport]

private def cvqcPrivate16_splitDataReport (n w : ℕ) : Qubits (n + w) ≃ Qubits n × Qubits w :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

private theorem cvqcPrivate16_splitDataReport_apply (n w : ℕ) (x : Qubits (n + w)) :
    cvqcPrivate16_splitDataReport n w x = (x ∘ dataWire n w, x ∘ reportWire n w) := rfl

/-- Summing the copied report wires reproduces exactly the sum of Born masses
of the projected input states. The final event inspects only the native data. -/
theorem runWithForgottenReport_event {n : ℕ} (out : List (Fin n)) (c : Layered n) (ψ : QState n)
    (event : Qubits n → Bool) :
    (∑ x : Qubits (n + out.length), if event (x ∘ dataWire n out.length) then
      ‖runLayered (runWithForgottenReport out c) (freshReport out ψ) x‖ ^ 2 else 0) =
    ∑ a : Qubits out.length, ∑ y : Qubits n, if event y then
      ‖runLayered c (project out a ψ) y‖ ^ 2 else 0 := by
  simp only [runWithForgottenReport_fiber]
  rw [Fintype.sum_equiv (cvqcPrivate16_splitDataReport n out.length) _
    (fun z => if event z.1 then ‖runLayered c (project out z.2 ψ) z.1‖ ^ 2 else 0)
    (by intro x; rw [cvqcPrivate16_splitDataReport_apply])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

end QSampVerif.NativeForgottenReport

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeControlledWord


set_option autoImplicit false

namespace QSampVerif.NativeControlledGates

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate17_offSupport {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin m) (h : ∀ j, i ≠ e j)
    (g : Instr n) : i ∉ (Steane.embedInstr e g).support := by
  cases g <;> simp [Steane.embedInstr, Instr.support, h]

structure ControlledWordLayout (n m : ℕ) where
  data : Fin n ↪ Fin m
  control : Fin m
  scratch : Fin m
  controlOffData : ∀ i, control ≠ data i
  scratchOffData : ∀ i, scratch ≠ data i
  distinct : control ≠ scratch

variable {n m : ℕ}

private def ControlledWordLayout.cvqcPrivate17_entry (L : ControlledWordLayout n m) (g : Instr n) : GuardedInstruction m L.scratch where
  flag := L.control
  gate := Steane.embedInstr L.data g
  flagFree := cvqcPrivate17_offSupport _ L.control L.controlOffData g
  ancillaFree := cvqcPrivate17_offSupport _ L.scratch L.scratchOffData g
  distinct := L.distinct

private def ControlledWordLayout.cvqcPrivate17_guards (L : ControlledWordLayout n m) (word : List (Instr n)) :=
  word.map L.cvqcPrivate17_entry

/-- A single control enables an entire native word. The same clean scratch
wire is shared by every controlled instruction. -/
def ControlledWordLayout.circuit (L : ControlledWordLayout n m) (word : List (Instr n)) : Layered m :=
  singletonLayers [guardedWord (L.cvqcPrivate17_guards word)]

/-- Relocating a controlled word preserves its gates, control and scratch wire. -/
theorem ControlledWordLayout.circuit_place {p q : ℕ} (L : ControlledWordLayout n m)
    (R : ControlledWordLayout p q) (e : Fin n ↪ Fin p) (f : Fin m ↪ Fin q)
    (hData : ∀ i, R.data (e i) = f (L.data i)) (hControl : R.control = f L.control)
    (hScratch : R.scratch = f L.scratch) (word : List (Instr n)) :
    R.circuit (word.map (Steane.embedInstr e)) = Steane.embedCircuit f (L.circuit word) := by
  have hGate (g : Instr n) : Steane.embedInstr R.data (Steane.embedInstr e g) =
      Steane.embedInstr f (Steane.embedInstr L.data g) := by
    cases g <;> simp only [Steane.embedInstr,hData]
  have hRelocate (a : GuardedInstruction m L.scratch) (flag scratch : Fin q) (g : Instr q)
      (hf : flag ∉ g.support) (ha : scratch ∉ g.support) (hfa : flag ≠ scratch)
      (hf' : flag = f a.flag) (ha' : scratch = f L.scratch) (hg' : g = Steane.embedInstr f a.gate) :
      controlledInstr flag scratch g hf ha hfa =
        (controlledInstr a.flag L.scratch a.gate a.flagFree a.ancillaFree a.distinct).map
          (Steane.embedInstr f) := by
    subst flag scratch g
    apply controlledInstr_embed
  have hEntry (g : Instr n) :
      let a := L.cvqcPrivate17_entry g
      let b := R.cvqcPrivate17_entry (Steane.embedInstr e g)
      controlledInstr b.flag R.scratch b.gate b.flagFree b.ancillaFree b.distinct =
        (controlledInstr a.flag L.scratch a.gate a.flagFree a.ancillaFree a.distinct).map
          (Steane.embedInstr f) := by
    exact hRelocate (L.cvqcPrivate17_entry g) _ _ _ _ _ _ hControl hScratch (hGate g)
  have hWord : guardedWord (R.cvqcPrivate17_guards (word.map (Steane.embedInstr e))) =
      (guardedWord (L.cvqcPrivate17_guards word)).map (Steane.embedInstr f) := by
    induction word with
    | nil => rfl
    | cons g gs ih =>
      simp only [ControlledWordLayout.cvqcPrivate17_guards, guardedWord, List.map_cons, List.flatMap_cons,
        List.map_append] at ih ⊢
      rw [hEntry g, ih]
  rw [ControlledWordLayout.circuit, hWord]
  simp only [ControlledWordLayout.circuit, singletonLayers, List.flatten_cons, List.flatten_nil,
    List.append_nil, Steane.embedCircuit, List.map_map]
  rfl

theorem ControlledWordLayout.circuit_valid (L : ControlledWordLayout n m) (word : List (Instr n)) :
    ∀ l ∈ L.circuit word, LayerOk l := singletonLayers_layerOk _

theorem ControlledWordLayout.circuit_numInstr_le (L : ControlledWordLayout n m) (word : List (Instr n)) :
    numInstr (L.circuit word) ≤ 75 * word.length := by
  rw [ControlledWordLayout.circuit, singletonLayers_numInstr]
  simpa [numInstr, ControlledWordLayout.cvqcPrivate17_guards] using guardedWord_length (L.cvqcPrivate17_guards word)

theorem ControlledWordLayout.run (L : ControlledWordLayout n m) (word : List (Instr n)) (ψ : QState m)
    (x : Qubits m) (hZero : x L.scratch = false) :
    runLayered (L.circuit word) ψ x = if x L.control then runLayer (word.map (Steane.embedInstr L.data)) ψ x else ψ x := by
  have hAll (a : GuardedInstruction m L.scratch) (ha : a ∈ L.cvqcPrivate17_guards word)
      (b : GuardedInstruction m L.scratch) (hb : b ∈ L.cvqcPrivate17_guards word) : a.flag ∉ b.gate.support := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
    exact cvqcPrivate17_offSupport L.data L.control L.controlOffData u
  have hWord : selectedWord (L.cvqcPrivate17_guards word) x = if x L.control then word.map (Steane.embedInstr L.data) else [] := by
    simp only [selectedWord, ControlledWordLayout.cvqcPrivate17_guards, List.filterMap_map]
    change word.filterMap (fun g => if x L.control then some (Steane.embedInstr L.data g) else none) = _
    cases x L.control <;> simp [List.filterMap_none, List.filterMap_eq_map']
  rw [ControlledWordLayout.circuit, singletonLayers_run]
  change runLayer (guardedWord (L.cvqcPrivate17_guards word)) ψ x = _
  rw [run_guardedWord _ hAll _ _ hZero, hWord]
  cases x L.control <;> rfl

theorem ControlledWordLayout.clean (L : ControlledWordLayout n m) (word : List (Instr n)) (ψ : QState m)
    (hψ : ∀ x, x L.scratch = true → ψ x = 0) (x : Qubits m) (hX : x L.scratch = true) :
    runLayered (L.circuit word) ψ x = 0 := by
  rw [ControlledWordLayout.circuit, singletonLayers_run]
  exact guardedWord_clean _ _ hψ _ hX

end QSampVerif.NativeControlledGates

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeEPR


set_option autoImplicit false

namespace QSampVerif.NativeEPR

open QAlgorithms QAlgorithms.Complexity

variable {n k : ℕ}

/-- Two disjoint ordered halves of the source EPR register. -/
structure Wires (n k : ℕ) where
  input : Fin k ↪ Fin n
  reference : Fin k ↪ Fin n
  disjoint : ∀ i j, input i ≠ reference j

private def cvqcPrivate18_gather (L : Wires n k) : NativeWireGather.Layout n k k where
  input := L.input
  output := L.reference
  route := some
  disjoint := L.disjoint

/-- Prepare one fresh Bell pair at each ordered data/reference address. -/
def circuit (L : Wires n k) : Layered n :=
  singletonLayers [(List.ofFn L.input).map Instr.h] ++ NativeWireGather.circuit (cvqcPrivate18_gather L)

theorem circuit_valid (L : Wires n k) : ∀ layer ∈ circuit L, LayerOk layer := by
  intro layer h
  rcases List.mem_append.mp h with h | h
  · exact singletonLayers_layerOk _ _ h
  · exact NativeWireGather.circuit_valid _ _ h

private theorem cvqcPrivate18_hWire_ofFn {m : ℕ} (w : List (Fin m)) :
    nativeLayeredWord (w.map RealInstr.h) = singletonLayers [w.map Instr.h] := by
  have h : (w.map RealInstr.h).flatMap nativeGateWord = w.map Instr.h := by
    induction w with
    | nil => rfl
    | cons i is ih => simp [nativeGateWord, ih]
  simp [nativeLayeredWord, h]

/-- A computational basis amplitude function. -/
def basis (b : Qubits n) : QState n := fun x => if x = b then 1 else 0

private theorem cvqcPrivate18_hadamardBasis (w : List (Fin n)) (hw : w.Nodup) (b x : Qubits n)
    (hBasis : ∀ i ∈ w, b i = false) :
    runLayered (singletonLayers [w.map Instr.h]) (basis b) x =
      if ∀ j, j ∉ w → x j = b j then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ w.length else 0 := by
  classical
  rw [← cvqcPrivate18_hWire_ofFn]
  let B : Qubits n → ℝ := fun y => if y = b then 1 else 0
  have hV : basis b = fun y => (B y : ℂ) := by
    funext j
    by_cases hj : j = b
    · simp [basis, B, hj]
    · simp [basis, B, hj]
  rw [hV, runLayered_nativeLayeredWord (w.map RealInstr.h) (by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    trivial) B]
  have h := run_hadamards_basis w hw b x hBasis
  change ((RealInstr.run (w.map RealInstr.h) b x : ℝ) : ℂ) = _
  rw [h]
  split <;> simp

/-- The native preparation gives the EPR tensor on its two ordered halves
and preserves the classical basis values on all other wires. -/
theorem run_on_basis (L : Wires n k) (b x : Qubits n)
    (hIn : ∀ i, b (L.input i) = false) (hReference : ∀ i, b (L.reference i) = false) :
    runLayered (circuit L) (basis b) x =
      if (∀ i, x (L.input i) = x (L.reference i)) ∧
          (∀ j, (¬∃ i, L.input i = j) → (¬∃ i, L.reference i = j) → x j = b j)
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k else 0 := by
  classical
  have hB j (hj : j ∈ List.ofFn L.input) : b j = false := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact hIn i
  rw [circuit, show ∀ (c d : Layered n), runLayered (c ++ d) (basis b) =
    runLayered d (runLayered c (basis b)) from fun _ _ => List.foldl_append ..,
    NativeWireGather.run_circuit,
    cvqcPrivate18_hadamardBasis _ (List.nodup_ofFn_ofInjective L.input.injective) b _ hB, List.length_ofFn]
  let z := NativeWireGather.gatherBasis (cvqcPrivate18_gather L) x
  have hx (a b : Bool) : xor a b = false ↔ a = b := by cases a <;> cases b <;> decide
  have hRef (i : Fin k) : z (L.reference i) = xor (x (L.reference i)) (x (L.input i)) := by
    exact NativeWireGather.gatherBasis_output (cvqcPrivate18_gather L) x i
  have hOut (j : Fin n) (hj : ¬∃ i, L.reference i = j) : z j = x j :=
    NativeWireGather.gatherBasis_outside (cvqcPrivate18_gather L) x j hj
  apply if_congr ?_ rfl (rfl : (0 : ℂ) = 0)
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j hj hr => ?_⟩
    · have hNot : L.reference i ∉ List.ofFn L.input := by
        intro he
        obtain ⟨j, he⟩ := List.mem_ofFn.mp he
        exact L.disjoint j i he
      exact ((hx _ _).mp ((hRef i).symm.trans ((h _ hNot).trans (hReference i)))).symm
    · exact (hOut j hr).symm.trans (h j (fun hm => hj (List.mem_ofFn.mp hm)))
  · rintro ⟨hEq, hZero⟩ j hj
    by_cases hr : ∃ i, L.reference i = j
    · obtain ⟨i, rfl⟩ := hr
      exact (hRef i).trans (((hx _ _).mpr (hEq i).symm).trans (hReference i).symm)
    · exact (hOut j hr).trans (hZero j (fun he => hj (List.mem_ofFn.mpr he)) hr)

theorem run_on_zero (L : Wires n k) (x : Qubits n) :
    runLayered (circuit L) (zeroState n) x =
      if (∀ i, x (L.input i) = x (L.reference i)) ∧
          (∀ j, (¬∃ i, L.input i = j) → (¬∃ i, L.reference i = j) → x j = false)
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k else 0 :=
  run_on_basis L (fun _ => false) x (fun _ => rfl) (fun _ => rfl)

end QSampVerif.NativeEPR

end


