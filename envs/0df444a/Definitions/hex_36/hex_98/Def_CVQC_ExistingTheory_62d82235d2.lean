-- Prove2me | Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
-- name    : CVQC_ExistingTheory_62d82235d2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:25:24.912438+00:00
-- url     : https://prove2.me/theorems/369875a6-19db-5203-8fcf-8396ec38922c
-- title:
--   Reversible register arithmetic and the Steane encoder compiler
-- statement:
--   The reversible comparison gates and unary and binary stack programs supply the classical control of the concatenated Steane encoder. The bundle records their correctness, the encoder’s action on the code basis, the extended Pauli representation, and the compiler from the encoding description to its layered implementation.
--
--   Lean source files are [QSampVerif_ReversibleComparison](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_ReversibleComparison.lean), [QSampVerif_UnaryTM2](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_UnaryTM2.lean), [QSampVerif_BinaryTM2](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_BinaryTM2.lean), [QSampVerif_SteaneEncoderCorrectness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_SteaneEncoderCorrectness.lean), [QSampVerif_ExtendedPauli](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_ExtendedPauli.lean), [Sol_QSampVerif_lemma_4_3](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Solutions/Sol_QSampVerif_lemma_4_3.lean), [QSampVerif_SteaneCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_SteaneCompiler.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_ReversibleComparison.lean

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

import Mathlib
import Mathlib.Computability.TuringMachine.Computable
import Definitions.hex_2b.hex_22.Def_CVQC_ExistingTheory_ebceed0806
import Theorems.hex_a3.hex_13.Thm_QSampVerif_runLayered_preserves_born_weight
import Definitions.hex_a4.hex_b8.Def_QSampVerif_updateCZ


section
-- LeanCVQC source module Definitions.QSampVerif_ReversibleComparison


set_option autoImplicit false

namespace QSampVerif

/-- Classical reversible gates, before translation to real quantum instructions. -/
inductive ReversibleBitGate where
  | flip (target : ℕ)
  | toffoli (control₁ control₂ target : ℕ)

namespace ReversibleBitGate

/-- Apply a classical reversible gate to a basis assignment. -/
def apply (g : ReversibleBitGate) (s : ℕ → Bool) : ℕ → Bool :=
  match g with
  | .flip t => Function.update s t (!s t)
  | .toffoli x y t => Function.update s t (xor (s t) (s x && s y))

/-- The wires read or modified by a gate. -/
def wires : ReversibleBitGate → List ℕ
  | .flip t => [t]
  | .toffoli x y t => [x, y, t]

/-- Both controls must be outside the target of a reversible gate. -/
def Valid : ReversibleBitGate → Prop
  | .flip _ => True
  | .toffoli x y t => x ≠ y ∧ x ≠ t ∧ y ≠ t

theorem involutive (g : ReversibleBitGate) (h : g.Valid) : Function.Involutive g.apply := by
  intro s
  funext i
  cases g with
  | flip t =>
    by_cases hi : i = t
    · subst i
      simp [apply]
    · simp [apply, hi]
  | toffoli x y t =>
    obtain ⟨_, hx, hy⟩ := h
    by_cases hi : i = t
    · subst i
      simp only [apply, Function.update_self, Function.update_of_ne hx, Function.update_of_ne hy]
      cases s t <;> cases (s x && s y) <;> rfl
    · simp [apply, hi]

/-- Apply gates in time order. -/
def run (gates : List ReversibleBitGate) (s : ℕ → Bool) : ℕ → Bool :=
  gates.foldl (fun state g => g.apply state) s

theorem run_append (u v : List ReversibleBitGate) (s : ℕ → Bool) :
    run (u ++ v) s = run v (run u s) := List.foldl_append ..

/-- Reverse the gate list to uncompute scratch registers. -/
theorem run_reverse_after (gates : List ReversibleBitGate) (s : ℕ → Bool)
    (h : ∀ g ∈ gates, g.Valid) : run gates.reverse (run gates s) = s := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, run_append]
    change g.apply (run gs.reverse (run gs (g.apply s))) = s
    rw [ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    exact involutive g (h g (List.mem_cons_self)) s

/-- Rename wires by an injective placement into a larger circuit. -/
def relabel (f : ℕ → ℕ) : ReversibleBitGate → ReversibleBitGate
  | .flip t => .flip (f t)
  | .toffoli x y t => .toffoli (f x) (f y) (f t)

theorem relabel_valid (f : ℕ → ℕ) (hf : Function.Injective f) (g : ReversibleBitGate) (hg : g.Valid) :
    (g.relabel f).Valid := by
  cases g with
  | flip => trivial
  | toffoli x y t => exact ⟨hf.ne hg.1, hf.ne hg.2.1, hf.ne hg.2.2⟩

private theorem cvqcPrivate1_apply_relabel (f : ℕ → ℕ) (hf : Function.Injective f) (g : ReversibleBitGate)
    (s : ℕ → Bool) : (g.relabel f).apply s ∘ f = g.apply (s ∘ f) := by
  funext i
  cases g <;> simp [relabel, apply, Function.update_apply, hf.eq_iff]

theorem run_relabel (f : ℕ → ℕ) (hf : Function.Injective f) (gates : List ReversibleBitGate)
    (s : ℕ → Bool) : run (gates.map (relabel f)) s ∘ f = run gates (s ∘ f) := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change run (gs.map (relabel f)) ((g.relabel f).apply s) ∘ f = run gs (g.apply (s ∘ f))
    rw [ih, cvqcPrivate1_apply_relabel _ hf]

theorem run_relabel_fixed (f : ℕ → ℕ) (gates : List ReversibleBitGate)
    (s : ℕ → Bool) (i : ℕ) (hi : ∀ j, i ≠ f j) :
    run (gates.map (relabel f)) s i = s i := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change run (gs.map (relabel f)) ((g.relabel f).apply s) i = s i
    rw [ih]
    cases g <;> simp [relabel, apply, hi]

end ReversibleBitGate

open ReversibleBitGate

/-- Add a more significant bit to the lower-prefix comparison result. -/
def compareBit (x previous threshold : Bool) : Bool :=
  if threshold then !x || previous else !x && previous

/-- Compute a comparison flag in a clean scratch bit, with both controls restored. -/
def compareBitGates (x previous out : ℕ) (threshold : Bool) : List ReversibleBitGate :=
  if threshold then
    [.flip previous, .toffoli x previous out, .flip previous, .flip out]
  else
    [.flip x, .toffoli x previous out, .flip x]

private theorem cvqcPrivate1_compareBitGates_run (x previous out : ℕ) (threshold : Bool) (s : ℕ → Bool)
    (hxp : x ≠ previous) (hxo : x ≠ out) (hpo : previous ≠ out) (hClean : s out = false) :
    run (compareBitGates x previous out threshold) s =
      Function.update s out (compareBit (s x) (s previous) threshold) := by
  funext i
  by_cases hi : i = out
  · subst i
    cases threshold <;> cases hx : s x <;> cases hp : s previous <;>
      simp [compareBitGates, run, apply, compareBit, hxp, hxp.symm, hxo, hxo.symm, hpo, hpo.symm,
        hClean, hx, hp]
  · by_cases hxi : i = x
    · subst i
      cases threshold <;>
        simp [compareBitGates, run, apply, hxp, hxp.symm, hxo, hxo.symm]
    · by_cases hpi : i = previous
      · subst i
        cases threshold <;>
          simp [compareBitGates, run, apply, hxp, hxp.symm, hpo, hpo.symm]
      · cases threshold <;>
          simp [compareBitGates, run, apply, hi, hxi, hpi]

/-- Comparison of a little-endian, constant threshold with a prefix of the ticket.
Wire `width + start` contains the preceding comparison result. Subsequent flags use
one fresh scratch wire per bit. -/
def comparePrefixGates (width : ℕ) : (start : ℕ) → List Bool → List ReversibleBitGate
  | _, [] => []
  | start, b :: bits =>
    compareBitGates start (width + start) (width + start + 1) b ++
      comparePrefixGates width (start + 1) bits

/-- Compare the lower prefix first and add one more significant bit at every step. -/
def comparePrefix : (ℕ → Bool) → ℕ → Bool → List Bool → Bool
  | _, _, previous, [] => previous
  | s, start, previous, b :: bits =>
    comparePrefix s (start + 1) (compareBit (s start) previous b) bits

private theorem cvqcPrivate1_comparePrefix_congr (s t : ℕ → Bool) (start : ℕ) (initial : Bool)
    (threshold : List Bool) (h : ∀ i, start ≤ i → i < start + threshold.length → s i = t i) :
    comparePrefix s start initial threshold = comparePrefix t start initial threshold := by
  induction threshold generalizing start initial with
  | nil => rfl
  | cons b bits ih =>
    simp only [comparePrefix]
    rw [h start le_rfl (by simp)]
    exact ih (start + 1) _ (fun i hlo hhi => h i (by omega) (by simp; omega))

theorem comparePrefixGates_result (width start : ℕ) (threshold : List Bool) (s : ℕ → Bool)
    (hBound : start + threshold.length ≤ width)
    (hClean : ∀ j, 0 < j → j ≤ threshold.length → s (width + start + j) = false) :
    run (comparePrefixGates width start threshold) s (width + start + threshold.length) =
      comparePrefix s start (s (width + start)) threshold := by
  induction threshold generalizing start s with
  | nil => rfl
  | cons b bits ih =>
    have hLength : (b :: bits).length = bits.length + 1 := rfl
    have hWidth : 0 < width := by omega
    rw [comparePrefixGates, run_append,
      cvqcPrivate1_compareBitGates_run _ _ _ _ _ (by omega) (by omega) (by omega)
        (hClean 1 (by omega) (by omega))]
    rw [show width + start + (b :: bits).length = width + (start + 1) + bits.length by omega]
    let next := Function.update s (width + start + 1) (compareBit (s start) (s (width + start)) b)
    change run (comparePrefixGates width (start + 1) bits) next
      (width + (start + 1) + bits.length) = _
    rw [ih (start + 1) next (by omega)]
    · rw [show width + (start + 1) = width + start + 1 by omega]
      simp only [comparePrefix, next, Function.update_self]
      apply cvqcPrivate1_comparePrefix_congr
      intro i _ hi
      rw [Function.update_of_ne (show i ≠ width + start + 1 by omega)]
    · intro j hj hj'
      simp only [next, Function.update_of_ne (show width + (start + 1) + j ≠ width + start + 1 by omega)]
      rw [show width + (start + 1) + j = width + start + (j + 1) by omega]
      exact hClean (j + 1) (by omega) (by omega)

/-- Only the comparison flags that start clean are modified by the comparator. -/
theorem comparePrefixGates_preserves (width start : ℕ) (threshold : List Bool) (s : ℕ → Bool)
    (hBound : start + threshold.length ≤ width)
    (hClean : ∀ j, 0 < j → j ≤ threshold.length → s (width + start + j) = false)
    (i : ℕ) (hi : i ≤ width + start ∨ width + start + threshold.length < i) :
    run (comparePrefixGates width start threshold) s i = s i := by
  induction threshold generalizing start s with
  | nil => rfl
  | cons b bits ih =>
    have hLength : (b :: bits).length = bits.length + 1 := rfl
    have hWidth : 0 < width := by omega
    rw [comparePrefixGates, run_append,
      cvqcPrivate1_compareBitGates_run _ _ _ _ _ (by omega) (by omega) (by omega)
        (hClean 1 (by omega) (by omega))]
    let next := Function.update s (width + start + 1) (compareBit (s start) (s (width + start)) b)
    change run (comparePrefixGates width (start + 1) bits) next i = s i
    rw [ih (start + 1) next (by omega) ?_ (by omega)]
    · exact Function.update_of_ne (show i ≠ width + start + 1 by omega) _ _
    · intro j hj hj'
      simp only [next, Function.update_of_ne (show width + (start + 1) + j ≠ width + start + 1 by omega)]
      rw [show width + (start + 1) + j = width + start + (j + 1) by omega]
      exact hClean (j + 1) (by omega) (by omega)

theorem comparePrefixGates_valid (width start : ℕ) (threshold : List Bool)
    (h : start + threshold.length ≤ width) :
    ∀ g ∈ comparePrefixGates width start threshold, g.Valid := by
  induction threshold generalizing start with
  | nil => simp [comparePrefixGates]
  | cons b bits ih =>
    intro g hg
    have hWidth : 0 < width := by simp at h; omega
    simp only [comparePrefixGates, List.mem_append] at hg
    rcases hg with hg | hg
    · have hG : ∀ k ∈ compareBitGates start (width + start) (width + start + 1) b, k.Valid := by
        have hxo : start ≠ width + start + 1 := by omega
        cases b <;> simp [compareBitGates, Valid, hWidth.ne', hxo]
      exact hG g hg
    · exact ih (start + 1) (by simpa using (show start + 1 + bits.length ≤ width by simp at h; omega)) g hg

theorem comparePrefixGates_length (width start : ℕ) (threshold : List Bool) :
    (comparePrefixGates width start threshold).length ≤ 4 * threshold.length := by
  induction threshold generalizing start with
  | nil => rfl
  | cons b bits ih =>
    have h := ih (start + 1)
    cases b <;> simp [comparePrefixGates, compareBitGates] <;> omega

theorem comparePrefixGates_wires (width start : ℕ) (threshold : List Bool)
    (hBound : start + threshold.length ≤ width) :
    ∀ g ∈ comparePrefixGates width start threshold, ∀ i ∈ g.wires, i ≤ 2 * width := by
  induction threshold generalizing start with
  | nil => simp [comparePrefixGates]
  | cons b bits ih =>
    intro g hg
    simp only [comparePrefixGates, List.mem_append] at hg
    rcases hg with hg | hg
    · have hCurrent : ∀ k ∈ compareBitGates start (width + start) (width + start + 1) b,
          ∀ i ∈ k.wires, i ≤ 2 * width := by
        simp only [List.length_cons] at hBound
        cases b <;> simp [compareBitGates, wires] <;> omega
      exact hCurrent g hg
    · exact ih (start + 1) (by simpa only [List.length_cons, add_assoc, add_comm 1] using hBound) g hg

/-- Decode a little-endian ticket interval from a consecutive range of basis wires. -/
def ticketNumber (s : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | start, n + 1 => (s start).toNat + 2 * ticketNumber s (start + 1) n

/-- The integer represented by a little-endian threshold. -/
def thresholdNumber : List Bool → ℕ
  | [] => 0
  | b :: bits => b.toNat + 2 * thresholdNumber bits

private theorem cvqcPrivate1_comparePrefix_value (s : ℕ → Bool) (start : ℕ) (initial : Bool)
    (threshold : List Bool) :
    let x := ticketNumber s start threshold.length
    let y := thresholdNumber threshold
    comparePrefix s start initial threshold = (decide (x < y) || (decide (x = y) && initial)) := by
  induction threshold generalizing start initial with
  | nil => simp [comparePrefix, ticketNumber, thresholdNumber]
  | cons c bits ih =>
    simp only [comparePrefix, List.length_cons, ticketNumber, thresholdNumber]
    rw [ih (start + 1) (compareBit (s start) initial c)]
    let X := ticketNumber s (start + 1) bits.length
    let Y := thresholdNumber bits
    by_cases hl : X < Y
    · have hFull : (s start).toNat + 2 * X < c.toNat + 2 * Y := by
        cases s start <;> cases c <;> simp_all [Bool.toNat] <;> omega
      simp [show ticketNumber s (start + 1) bits.length < thresholdNumber bits from hl, hFull, X, Y]
    · by_cases he : X = Y
      · change ticketNumber s (start + 1) bits.length = thresholdNumber bits at he
        rw [he]
        cases s start <;> cases c <;> cases initial <;> simp [compareBit, Bool.toNat]
      · have hStrict : Y < X := by omega
        have hFull : c.toNat + 2 * Y < (s start).toNat + 2 * X := by
          cases s start <;> cases c <;> simp_all [Bool.toNat] <;> omega
        simp [show ¬ ticketNumber s (start + 1) bits.length < thresholdNumber bits from hl,
          show ticketNumber s (start + 1) bits.length ≠ thresholdNumber bits from he,
          show ¬ (s start).toNat + 2 * X < c.toNat + 2 * Y from not_lt_of_gt hFull,
          show (s start).toNat + 2 * X ≠ c.toNat + 2 * Y from hFull.ne', X, Y]

/-- With clean scratch wires, the last flag is precisely the comparison of the binary
ticket with the constant threshold. -/
theorem compareTicketGates_result (threshold : List Bool) (s : ℕ → Bool)
    (hClean : ∀ j ≤ threshold.length, s (threshold.length + j) = false) :
    run (comparePrefixGates threshold.length 0 threshold) s (2 * threshold.length) =
      decide (ticketNumber s 0 threshold.length < thresholdNumber threshold) := by
  have h := comparePrefixGates_result threshold.length 0 threshold s (by simp)
    (fun j _ hj => by simpa using hClean j hj)
  simp only [Nat.add_zero] at h
  rw [two_mul, h, show s threshold.length = false by simpa using hClean 0 (by omega),
    cvqcPrivate1_comparePrefix_value]
  simp

private theorem cvqcPrivate1_ticketNumber_congr (s t : ℕ → Bool) (start width : ℕ)
    (h : ∀ i, start ≤ i → i < start + width → s i = t i) :
    ticketNumber s start width = ticketNumber t start width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    rw [ticketNumber, ticketNumber, h start le_rfl (by omega)]
    rw [ih (start + 1) (fun i hlo hhi => h i (by omega) (by omega))]

/-- Leave the ticket itself in place and move its comparison scratch wires. -/
def shiftComparisonScratch (width shift i : ℕ) : ℕ := if i < width then i else i + shift

private theorem cvqcPrivate1_shiftComparisonScratch_injective (width shift : ℕ) :
    Function.Injective (shiftComparisonScratch width shift) := by
  intro i j h
  unfold shiftComparisonScratch at h
  split_ifs at h <;> omega

/-- Compute the two comparisons for a half-open interval and set the final interval flag.
The ticket occupies the first `width` wires, and the comparisons use disjoint scratch blocks. -/
def intervalFlagGates (width : ℕ) (lower upper : List Bool) : List ReversibleBitGate :=
  comparePrefixGates width 0 lower ++
    (comparePrefixGates width 0 upper).map (relabel (shiftComparisonScratch width (width + 1))) ++
    [.flip (2 * width), .toffoli (2 * width) (3 * width + 1) (3 * width + 2), .flip (2 * width)]

private theorem cvqcPrivate1_interval_finish (a b c : ℕ) (s : ℕ → Bool)
    (hab : a ≠ b) (hac : a ≠ c) (hc : s c = false) :
    run [.flip a, .toffoli a b c, .flip a] s c = (!s a && s b) := by
  simp [apply, run, hab.symm, hac, hac.symm, hc]

theorem intervalFlagGates_result (width : ℕ) (lower upper : List Bool) (s : ℕ → Bool)
    (hLower : lower.length = width) (hUpper : upper.length = width)
    (hClean : ∀ j, width ≤ j → j ≤ 3 * width + 2 → s j = false) :
    run (intervalFlagGates width lower upper) s (3 * width + 2) =
      decide (thresholdNumber lower ≤ ticketNumber s 0 width ∧
        ticketNumber s 0 width < thresholdNumber upper) := by
  let L := comparePrefixGates width 0 lower
  let U := comparePrefixGates width 0 upper
  let f := shiftComparisonScratch width (width + 1)
  let l := run L s
  let u := run (U.map (relabel f)) l
  have hLclean (j : ℕ) (hj : j ≤ lower.length) : s (lower.length + j) = false :=
    hClean _ (by omega) (by omega)
  have hPreserve (i : ℕ) (hi : i ≤ width ∨ 2 * width < i) : l i = s i := by
    apply comparePrefixGates_preserves width 0 lower s (by omega)
    · intro j _ hj
      simpa [hLower] using hLclean j hj
    · omega
  have hLow : l (2 * width) = decide (ticketNumber s 0 width < thresholdNumber lower) := by
    simpa only [hLower] using compareTicketGates_result lower s hLclean
  have hUclean (j : ℕ) (hj : j ≤ upper.length) : (l ∘ f) (upper.length + j) = false := by
    change l (f (upper.length + j)) = false
    rw [show f (upper.length + j) = 2 * width + j + 1 by
      simp [f, shiftComparisonScratch, hUpper, Nat.not_lt.mpr (show width ≤ width + j by omega)]
      omega]
    rw [hPreserve _ (Or.inr (by omega))]
    exact hClean _ (by omega) (by omega)
  have hUF := congrFun (run_relabel f (cvqcPrivate1_shiftComparisonScratch_injective ..) U l) (2 * width)
  have hRead : ticketNumber (l ∘ f) 0 width = ticketNumber s 0 width := by
    apply cvqcPrivate1_ticketNumber_congr
    intro i _ hi
    change l (f i) = s i
    simp only [f, shiftComparisonScratch, if_pos (by omega : i < width)]
    exact hPreserve i (Or.inl (by omega))
  have hUp : u (3 * width + 1) =
      decide (ticketNumber s 0 width < thresholdNumber upper) := by
    have hLoc : f (2 * width) = 3 * width + 1 := by
      simp only [f, shiftComparisonScratch, if_neg (by omega : ¬2 * width < width)]
      omega
    have hCalc := compareTicketGates_result upper (l ∘ f) hUclean
    simp only [hUpper, hRead] at hCalc
    exact (show u (3 * width + 1) = run U (l ∘ f) (2 * width) from hLoc ▸ hUF).trans hCalc
  have hLow' : u (2 * width) = l (2 * width) := by
    apply run_relabel_fixed
    intro j
    simp only [f, shiftComparisonScratch]
    split <;> omega
  have hFlag : u (3 * width + 2) = false := by
    have hFixed : u (3 * width + 2) = l (3 * width + 2) := by
      -- The renamed comparator uses the original ticket and indices at most `3 * width + 1`.
      let j := 2 * width + 1
      have hLoc : f j = 3 * width + 2 := by
        simp only [j, f, shiftComparisonScratch, if_neg (by omega : ¬2 * width + 1 < width)]
        omega
      have hf := congrFun (run_relabel f (cvqcPrivate1_shiftComparisonScratch_injective ..) U l) j
      rw [Function.comp_apply, hLoc] at hf
      refine hf.trans ?_
      have hPres := comparePrefixGates_preserves width 0 upper (l ∘ f) (by omega)
        (fun k _ hk => by simpa [hUpper] using hUclean k hk) j (Or.inr (by dsimp [j]; omega))
      simpa only [Function.comp_apply, hLoc] using hPres
    rw [hFixed, hPreserve _ (Or.inr (by omega))]
    exact hClean _ (by omega) le_rfl
  rw [intervalFlagGates, run_append, run_append]
  change run _ u (3 * width + 2) = _
  rw [cvqcPrivate1_interval_finish _ _ _ u (by omega) (by omega) hFlag, hLow', hLow, hUp]
  by_cases hlo : ticketNumber s 0 width < thresholdNumber lower <;>
    by_cases hup : ticketNumber s 0 width < thresholdNumber upper <;>
      simp [hlo, hup, Nat.not_lt.mp, show ¬ thresholdNumber lower ≤ ticketNumber s 0 width ↔
        ticketNumber s 0 width < thresholdNumber lower by omega]

theorem intervalFlagGates_valid (width : ℕ) (lower upper : List Bool)
    (hLower : lower.length ≤ width) (hUpper : upper.length ≤ width) :
    ∀ g ∈ intervalFlagGates width lower upper, g.Valid := by
  have hL := comparePrefixGates_valid width 0 lower (by simpa)
  have hU := comparePrefixGates_valid width 0 upper (by simpa)
  intro g hg
  simp only [intervalFlagGates, List.mem_append, List.mem_map] at hg
  rcases hg with (h | ⟨k, hk, rfl⟩) | h
  · exact hL g h
  · exact relabel_valid _ (cvqcPrivate1_shiftComparisonScratch_injective ..) k (hU k hk)
  · have hFin : ∀ k ∈ ([.flip (2 * width),
      .toffoli (2 * width) (3 * width + 1) (3 * width + 2), .flip (2 * width)] : List ReversibleBitGate), k.Valid := by
      simp [Valid, show 2 * width ≠ 3 * width + 1 by omega,
        show 2 * width ≠ 3 * width + 2 by omega]
    exact hFin g h

theorem intervalFlagGates_length (width : ℕ) (lower upper : List Bool) :
    (intervalFlagGates width lower upper).length ≤ 4 * (lower.length + upper.length) + 3 := by
  have hL := comparePrefixGates_length width 0 lower
  have hU := comparePrefixGates_length width 0 upper
  simp only [intervalFlagGates, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

theorem intervalFlagGates_wires (width : ℕ) (lower upper : List Bool)
    (hLower : lower.length ≤ width) (hUpper : upper.length ≤ width) :
    ∀ g ∈ intervalFlagGates width lower upper, ∀ i ∈ g.wires, i ≤ 3 * width + 2 := by
  have hL := comparePrefixGates_wires width 0 lower (by simpa)
  have hU := comparePrefixGates_wires width 0 upper (by simpa)
  have hRename (f : ℕ → ℕ) (g : ReversibleBitGate) : (g.relabel f).wires = g.wires.map f := by
    cases g <;> rfl
  intro g hg i hi
  simp only [intervalFlagGates, List.mem_append, List.mem_map] at hg
  rcases hg with (h | ⟨k, hk, rfl⟩) | h
  · have := hL g h i hi
    omega
  · rw [hRename] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have := hU k hk j hj
    unfold shiftComparisonScratch
    split <;> omega
  · have hFin : ∀ k ∈ ([.flip (2 * width),
        .toffoli (2 * width) (3 * width + 1) (3 * width + 2), .flip (2 * width)] : List ReversibleBitGate),
        ∀ j ∈ k.wires, j ≤ 3 * width + 2 := by
      simp [wires]
      omega
    exact hFin g h i hi

/-- Uncomputing an interval flag restores all registers exactly when the selected action
leaves the ticket and comparison bits in place. This equation is the no-action case and
also supplies the reversal identity for the interval implementation. -/
theorem intervalFlagGates_uncompute (width : ℕ) (lower upper : List Bool)
    (hLower : lower.length ≤ width) (hUpper : upper.length ≤ width) (s : ℕ → Bool) :
    run (intervalFlagGates width lower upper).reverse (run (intervalFlagGates width lower upper) s) = s :=
  run_reverse_after _ _ (intervalFlagGates_valid width lower upper hLower hUpper)

end QSampVerif

end

section
-- LeanCVQC source module Definitions.QSampVerif_UnaryTM2


/-!
# Boolean stack loops

A sweep consumes one source stack, applies a fixed finite list of writes
at each symbol, and then runs its continuation. Its runtime counts one
transition for each symbol and one for the empty stack.
-/

set_option autoImplicit false

namespace QSampVerif.Steane.UnaryTM2

open StateTransition Turing Turing.TM2

universe u v w

variable {K : Type u} {Λ : Type v}

abbrev Stacks (K : Type u) := K → List Bool
abbrev Stmt (K : Type u) (Λ : Type v) := TM2.Stmt (fun _ : K => Bool) Λ (Option Bool)
abbrev Cfg (K : Type u) (Λ : Type v) := TM2.Cfg (fun _ : K => Bool) Λ (Option Bool)

/-- A configuration at the entry to a stack loop has an empty local register. -/
def cfg (label : Λ) (data : Stacks K) : Cfg K Λ :=
  ⟨some label, none, data⟩

/-- Jump to the next label after clearing the local register. -/
def jump (label : Λ) : Stmt K Λ := .load (fun _ => none) (.goto fun _ => label)

/-- Push a fixed sequence of symbols, in the listed order, and run the continuation. -/
def write (letters : List (K × Bool)) (tail : Stmt K Λ) : Stmt K Λ :=
  letters.foldr (fun (stack, bit) tail => .push stack (fun _ => bit) tail) tail

/-- Pop one bit and select its continuation, with a separate continuation for an empty stack. -/
def onPop (stack : K) (present : Bool → Stmt K Λ) (absent : Stmt K Λ) : Stmt K Λ :=
  .pop stack (fun _ result => result) (.branch Option.isSome
    (.branch (Option.getD · false) (present true) (present false)) absent)

variable [DecidableEq K]

/-- The stack update performed by `write`. -/
def deposit (letters : List (K × Bool)) (S : Stacks K) : Stacks K :=
  letters.foldl (fun S (stack, bit) => Function.update S stack (bit :: S stack)) S

theorem deposit_append (first second : List (K × Bool)) (S : Stacks K) :
    deposit (first ++ second) S = deposit second (deposit first S) :=
  List.foldl_append

theorem deposit_apply (letters : List (K × Bool)) (S : Stacks K) (stack : K) :
    deposit letters S stack =
      (letters.filterMap fun (k, b) => if k = stack then some b else none).reverse ++ S stack := by
  induction letters generalizing S with
  | nil => rfl
  | cons a letters ih =>
    rcases a with ⟨k, b⟩
    change deposit letters (Function.update S k (b :: S k)) stack = _
    rw [ih]
    by_cases h : stack = k
    · subst k
      simp [List.append_assoc]
    · simp [h, Ne.symm h]

theorem deposit_flatMap_apply (bytes : List Bool) (letters : Bool → List (K × Bool))
    (S : Stacks K) (stack : K) :
    deposit (bytes.flatMap letters) S stack =
      (bytes.flatMap fun b => (letters b).filterMap
        (fun (k, bit) => if k = stack then some bit else none)).reverse ++ S stack := by
  rw [deposit_apply, List.filterMap_flatMap]

theorem deposit_replicate_apply (n : ℕ) (letters : List (K × Bool)) (S : Stacks K)
    (stack : K) :
    deposit (List.replicate n letters).flatten S stack =
      (List.replicate n
        (letters.filterMap fun (k, b) => if k = stack then some b else none).reverse).flatten ++
          S stack := by
  simp only [deposit_apply, List.filterMap_flatten, List.map_replicate, List.reverse_flatten,
    List.reverse_replicate]

theorem deposit_other (letters : List (K × Bool)) (S : Stacks K) (source : K)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) :
    deposit letters S source = S source := by
  induction letters generalizing S with
  | nil => rfl
  | cons a letters ih =>
    rcases a with ⟨target, bit⟩
    change deposit letters (Function.update S target (bit :: S target)) source = _
    rw [ih _ (fun lt h => hLetters lt (List.mem_cons_of_mem _ h))]
    exact Function.update_of_ne (hLetters _ (List.mem_cons_self ..)).symm _ _

private theorem cvqcPrivate2_deposit_overwrite (letters : List (K × Bool)) (source : K)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K) (old new : List Bool) :
    Function.update (deposit letters (Function.update S source old)) source new =
      deposit letters (Function.update S source new) := by
  funext stack
  by_cases h : stack = source
  · subst stack
    rw [Function.update_self, deposit_other letters _ _ hLetters, Function.update_self]
  · simp [deposit_apply, h]

theorem stepAux_write (letters : List (K × Bool)) (tail : Stmt K Λ)
    (state : Option Bool) (S : Stacks K) :
    stepAux (write letters tail) state S = stepAux tail state (deposit letters S) := by
  induction letters generalizing S with
  | nil => rfl
  | cons lt letters ih =>
    rcases lt with ⟨stack, bit⟩
    simp only [write, List.foldr_cons, stepAux.eq_1, deposit, List.foldl_cons]
    exact ih _

theorem stepAux_jump (label : Λ) (state : Option Bool) (S : Stacks K) :
    stepAux (jump label) state S = cfg label S := rfl

theorem stepAux_onPop (stack : K) (present : Bool → Stmt K Λ) (absent : Stmt K Λ)
    (state : Option Bool) (S : Stacks K) :
    stepAux (onPop stack present absent) state S =
      match S stack with
      | [] => stepAux absent none S
      | b :: tail => stepAux (present b) (some b) (Function.update S stack tail) := by
  cases hs : S stack with
  | nil =>
    simp [onPop, hs, show Function.update S stack [] = S by rw [← hs, Function.update_eq_self]]
  | cons bit tail => cases bit <;> simp [onPop, hs]

/-- A single successful transition as a bounded execution. -/
def oneStep {step : Cfg K Λ → Option (Cfg K Λ)} {a b : Cfg K Λ}
    (h : step a = some b) : EvalsToInTime step a (some b) 1 where
  steps := 1
  evals_in_steps := h
  steps_le_m := le_rfl

/-- Sequence two bounded executions, listing their budgets in execution order. -/
def thenRun {step : Cfg K Λ → Option (Cfg K Λ)} {a b c : Cfg K Λ} {m n : ℕ}
    (first : EvalsToInTime step a (some b) m) (second : EvalsToInTime step b (some c) n) :
    EvalsToInTime step a (some c) (m + n) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ first second

/-- Increase the permitted number of steps without changing the execution. -/
def weaken {step : Cfg K Λ → Option (Cfg K Λ)} {a b : Cfg K Λ} {m n : ℕ}
    (execution : EvalsToInTime step a (some b) m) (h : m ≤ n) :
    EvalsToInTime step a (some b) n :=
  ⟨execution.toEvalsTo, execution.steps_le_m.trans h⟩

/-- Repeatedly consume one bit from a source and write to other stacks. -/
def sweep (source : K) (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ) :
    Stmt K Λ :=
  onPop source (fun bit => write (letters bit) (jump again)) done

theorem step_sweep (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done) (S : Stacks K) :
    TM2.step program (cfg again S) = some
      (match S source with
      | [] => stepAux done none S
      | bit :: tail => cfg again (deposit (letters bit) (Function.update S source tail))) := by
  change some (stepAux (program again) none S) = _
  rw [hProgram, sweep, stepAux_onPop]
  split
  · rfl
  · rw [stepAux_write, stepAux_jump]

private def cvqcPrivate2_sweepExecutionAux (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done)
    (hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source)
    (bytes : List Bool) (S : Stacks K) (hS : S source = bytes) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (bytes.flatMap letters) (Function.update S source []))))
      (bytes.length + 1) := by
  induction bytes generalizing S with
  | nil =>
    have hUpdate : Function.update S source [] = S := by rw [← hS, Function.update_eq_self]
    apply oneStep
    rw [step_sweep program source letters again done hProgram S, hS]
    simp only [List.flatMap_nil, deposit, List.foldl_nil, hUpdate]
  | cons bit bytes ih =>
    let S' := deposit (letters bit) (Function.update S source bytes)
    have hS' : S' source = bytes := by
      rw [show S' = deposit (letters bit) (Function.update S source bytes) from rfl,
        deposit_other _ _ _ (hLetters bit), Function.update_self]
    have hStep : TM2.step program (cfg again S) = some (cfg again S') := by
      rw [step_sweep program source letters again done hProgram S, hS]
    have h := thenRun (oneStep hStep) (ih S' hS')
    simpa only [S', List.flatMap_cons, deposit_append, cvqcPrivate2_deposit_overwrite _ _ (hLetters bit),
      List.length_cons, Nat.add_comm 1] using h

/-- A sweep consumes the entire source and performs its writes in source order within
`source.length + 1` transitions. The per-bit writes must leave the source untouched. -/
def sweepExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done)
    (hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit ((S source).flatMap letters) (Function.update S source []))))
      ((S source).length + 1) :=
  cvqcPrivate2_sweepExecutionAux program source letters again done hProgram hLetters (S source) S rfl

private def cvqcPrivate2_popQuota (source : K) : ℕ → Stmt K Λ → Stmt K Λ → Stmt K Λ
  | 0, success, _ => success
  | quota + 1, success, exhausted =>
      onPop source (fun _ => cvqcPrivate2_popQuota source quota success exhausted) exhausted

private theorem cvqcPrivate2_stepAux_popQuota (source : K) (quota : ℕ) (success exhausted : Stmt K Λ)
    (hSuccess : ∀ state S, stepAux success state S = stepAux success none S)
    (state : Option Bool) (S : Stacks K) :
    stepAux (cvqcPrivate2_popQuota source quota success exhausted) state S =
      if quota ≤ (S source).length then
        stepAux success none (Function.update S source ((S source).drop quota))
      else stepAux exhausted none (Function.update S source []) := by
  induction quota generalizing state S with
  | zero => simp [cvqcPrivate2_popQuota, hSuccess, Function.update_eq_self]
  | succ quota ih =>
    rw [cvqcPrivate2_popQuota, stepAux_onPop]
    cases hs : S source with
    | nil =>
      have hUpdate : Function.update S source [] = S := by rw [← hs, Function.update_eq_self]
      simp [hUpdate]
    | cons bit tail => simp [ih, Function.update_idem]

/-- Consume groups of a fixed size and write the same symbols after each full group. The
continuation runs once the source is exhausted, after discarding any short final group. -/
def divide (source : K) (quota : ℕ) (letters : List (K × Bool)) (again : Λ)
    (done : Stmt K Λ) : Stmt K Λ :=
  cvqcPrivate2_popQuota source quota (write letters (jump again)) done

theorem step_divide (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (S : Stacks K) :
    TM2.step program (cfg again S) =
      if quota ≤ (S source).length then
        some (cfg again (deposit letters (Function.update S source ((S source).drop quota))))
      else some (stepAux done none (Function.update S source [])) := by
  change some (stepAux (program again) none S) = _
  rw [hProgram, divide, cvqcPrivate2_stepAux_popQuota]
  · split <;> simp [stepAux_write, stepAux_jump]
  · intro state data
    simp [stepAux_write, stepAux_jump]

private def cvqcPrivate2_divideExecutionAux (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (hQuota : 0 < quota)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source)
    (bytes : List Bool) (S : Stacks K) (hS : S source = bytes) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (List.replicate (bytes.length / quota) letters).flatten
        (Function.update S source [])))) (bytes.length / quota + 1) := by
  by_cases hFull : quota ≤ bytes.length
  · let rest := bytes.drop quota
    let S' := deposit letters (Function.update S source rest)
    have hS' : S' source = rest := by
      rw [show S' = deposit letters (Function.update S source rest) from rfl,
        deposit_other _ _ _ hLetters, Function.update_self]
    have hStep : TM2.step program (cfg again S) = some (cfg again S') := by
      rw [step_divide program source quota letters again done hProgram S, hS, if_pos hFull]
    have hTail := cvqcPrivate2_divideExecutionAux program source quota letters again done hProgram hQuota
      hLetters rest S' hS'
    have h := thenRun (oneStep hStep) hTail
    have hLen : rest.length + quota = bytes.length := by
      simp only [rest, List.length_drop]
      exact Nat.sub_add_cancel hFull
    have hDiv : rest.length / quota + 1 = bytes.length / quota := by
      rw [← hLen, Nat.add_div_right _ hQuota]
    simp only [← hDiv, List.replicate_succ, List.flatten_cons, deposit_append, ←
      cvqcPrivate2_deposit_overwrite letters source hLetters S rest []]
    simpa only [Nat.add_comm 1, S'] using h
  · have hDiv : bytes.length / quota = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hFull)
    rw [hDiv]
    apply oneStep
    rw [step_divide program source quota letters again done hProgram S, hS, if_neg hFull]
    rfl
termination_by bytes.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- A fixed-quota loop takes one transition per complete group and one final transition. -/
def divideExecution (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (hQuota : 0 < quota)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (List.replicate ((S source).length / quota) letters).flatten
        (Function.update S source [])))) ((S source).length / quota + 1) :=
  cvqcPrivate2_divideExecutionAux program source quota letters again done hProgram hQuota hLetters (S source) S rfl

/-- Read the initial unary field, including its false delimiter, then run the continuation. -/
def scanUnaryWithDefault (source : K) (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ) :
    Stmt K Λ :=
  onPop source (fun bit => if bit then write letters (jump again) else done) exhausted

theorem step_scanUnaryWithDefault_true (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (S : Stacks K) (tail : List Bool) (hSource : S source = true :: tail) :
    TM2.step program (cfg again S) =
      some (cfg again (deposit letters (Function.update S source tail))) := by
  change some (stepAux (program again) none S) = _
  simp [hProgram, scanUnaryWithDefault, stepAux_onPop, hSource, stepAux_write, stepAux_jump]

theorem step_scanUnaryWithDefault_false (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (S : Stacks K) (tail : List Bool) (hSource : S source = false :: tail) :
    TM2.step program (cfg again S) =
      some (stepAux done (some false) (Function.update S source tail)) := by
  change some (stepAux (program again) none S) = _
  simp [hProgram, scanUnaryWithDefault, stepAux_onPop, hSource]

/-- A terminated unary field of length `n` is processed in `n+1` transitions, with one
copy of the fixed writes for each true symbol. -/
def scanUnaryWithDefaultExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K)
    (n : ℕ) (tail : List Bool) (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done (some false) (deposit (List.replicate n letters).flatten
        (Function.update S source tail)))) (n + 1) := by
  induction n generalizing S with
  | zero =>
    change S source = false :: tail at hSource
    exact oneStep (step_scanUnaryWithDefault_false program source letters again done exhausted hProgram S tail hSource)
  | succ n ih =>
    let rest := List.replicate n true ++ false :: tail
    let S' := deposit letters (Function.update S source rest)
    have hStep : TM2.step program (cfg again S) = some (cfg again S') :=
      step_scanUnaryWithDefault_true program source letters again done exhausted hProgram S rest hSource
    have hS' : S' source = rest := by
      rw [show S' = deposit letters (Function.update S source rest) from rfl,
        deposit_other _ _ _ hLetters, Function.update_self]
    have h := thenRun (oneStep hStep) (ih S' hS')
    simp only [List.replicate_succ, List.flatten_cons, deposit_append,
      ← cvqcPrivate2_deposit_overwrite letters source hLetters S rest tail]
    simpa only [Nat.add_comm 1, S'] using h


/-- A unary scan whose delimiter and empty-input continuations agree. -/
def scanUnary (source : K) (letters : List (K × Bool)) (again : Λ)
    (done : Stmt K Λ) : Stmt K Λ :=
  scanUnaryWithDefault source letters again done done

theorem step_scanUnary_true (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (S : Stacks K) (tail : List Bool) (hSource : S source = true :: tail) :
    TM2.step program (cfg again S) =
      some (cfg again (deposit letters (Function.update S source tail))) :=
  step_scanUnaryWithDefault_true program source letters again done done hProgram S tail hSource

theorem step_scanUnary_false (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (S : Stacks K) (tail : List Bool) (hSource : S source = false :: tail) :
    TM2.step program (cfg again S) =
      some (stepAux done (some false) (Function.update S source tail)) :=
  step_scanUnaryWithDefault_false program source letters again done done hProgram S tail hSource

/-- A terminated unary field is processed in one transition per true symbol and one for
the delimiter. -/
def scanUnaryExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K)
    (n : ℕ) (tail : List Bool) (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done (some false) (deposit (List.replicate n letters).flatten
        (Function.update S source tail)))) (n + 1) :=
  scanUnaryWithDefaultExecution program source letters again done done hProgram hLetters S n tail
    hSource

/-- Consume a unary field, advancing the control label for each true symbol. -/
def countUnary {R : Type w} (source : K) (label : R → Λ) (advance : R → R)
    (done exhausted : R → Stmt K Λ) (state : R) : Stmt K Λ :=
  onPop source (fun bit => if bit then jump (label (advance state)) else done state)
    (exhausted state)

/-- Reading a terminated unary field of length `n` applies the control update `n` times and
takes `n+1` transitions, including the delimiter. -/
def countUnaryExecution {R : Type w} (program : Λ → Stmt K Λ) (source : K)
    (label : R → Λ) (advance : R → R) (done exhausted : R → Stmt K Λ)
    (hProgram : ∀ r, program (label r) = countUnary source label advance done exhausted r)
    (state : R) (S : Stacks K) (n : ℕ) (tail : List Bool)
    (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg (label state) S)
      (some (stepAux (done (advance^[n] state)) (some false) (Function.update S source tail)))
      (n + 1) := by
  induction n generalizing state S with
  | zero =>
    apply oneStep
    change some (stepAux (program (label state)) none S) = _
    simp [hProgram, countUnary, stepAux_onPop, hSource]
  | succ n ih =>
    let rest := List.replicate n true ++ false :: tail
    let S' := Function.update S source rest
    have hStep : TM2.step program (cfg (label state) S) =
        some (cfg (label (advance state)) S') := by
      change some (stepAux (program (label state)) none S) = _
      have hCons : S source = true :: rest := hSource
      simp [hProgram, countUnary, stepAux_onPop, hCons, stepAux_jump, S']
    have hTail := ih (advance state) S' (by simp [S', rest])
    simpa only [S', Function.iterate_succ_apply, Function.update_idem, Nat.add_comm 1] using
      thenRun (oneStep hStep) hTail

end QSampVerif.Steane.UnaryTM2

end

section
-- LeanCVQC source module Definitions.QSampVerif_BinaryTM2


set_option autoImplicit false

namespace QSampVerif.BinaryTM2

open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2

/-- Interpret a stack as a little-endian binary integer. -/
def value : List Bool → ℕ
  | [] => 0
  | bit :: bits => bit.toNat + 2 * value bits

theorem value_lt (bits : List Bool) : value bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    rw [value, List.length_cons, pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem eq_of_length_eq_value_eq {xs ys : List Bool} (hLength : xs.length = ys.length)
    (hValue : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLength
    | cons y ys =>
      have hTail : xs.length = ys.length := by simpa using hLength
      cases x <;> cases y <;> simp only [value, Bool.toNat_false, Bool.toNat_true] at hValue
      · rw [ih hTail (by omega)]
      · omega
      · omega
      · rw [ih hTail (by omega)]

/-- The low bit of a binary subtraction with an incoming borrow. -/
def diff (borrow x y : Bool) : Bool := xor (xor x y) borrow

/-- The next borrow after subtracting the current digits and the incoming borrow. -/
def nextBorrow (borrow x y : Bool) : Bool := (!x && (y || borrow)) || (y && borrow)

private theorem cvqcPrivate3_diff_value (borrow x y : Bool) :
    (diff borrow x y).toNat + y.toNat + borrow.toNat =
      x.toNat + 2 * (nextBorrow borrow x y).toNat := by
  cases borrow <;> cases x <;> cases y <;> decide

/-- Subtract equal-width binary words, returning low bits and the final borrow. -/
def subtract : List Bool → List Bool → Bool → List Bool × Bool
  | x :: xs, y :: ys, borrow =>
    let r := subtract xs ys (nextBorrow borrow x y)
    (diff borrow x y :: r.1, r.2)
  | _, _, borrow => ([], borrow)

theorem subtract_length {xs ys : List Bool} (h : xs.length = ys.length) (borrow : Bool) :
    (subtract xs ys borrow).1.length = xs.length := by
  induction xs generalizing ys borrow with
  | nil => cases ys <;> simp_all [subtract]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hLength : xs.length = ys.length := by simpa using h
      simpa only [subtract, List.length_cons] using
        congrArg Nat.succ (ih hLength (nextBorrow borrow x y))

theorem subtract_value {xs ys : List Bool} (h : xs.length = ys.length) (borrow : Bool) :
    value (subtract xs ys borrow).1 + value ys + borrow.toNat =
      value xs + 2 ^ xs.length * (subtract xs ys borrow).2.toNat := by
  induction xs generalizing ys borrow with
  | nil =>
    cases ys with
    | nil => simp [subtract, value]
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hLength : xs.length = ys.length := by simpa using h
      have hTail := ih hLength (nextBorrow borrow x y)
      have hLow := cvqcPrivate3_diff_value borrow x y
      simp only [subtract, value, List.length_cons, pow_succ]
      rw [Nat.mul_right_comm]
      omega

theorem subtract_noBorrow_iff {xs ys : List Bool} (h : xs.length = ys.length) (borrow : Bool) :
    (subtract xs ys borrow).2 = false ↔ value ys + borrow.toNat ≤ value xs := by
  have hEq := subtract_value h borrow
  have hBound := value_lt (subtract xs ys borrow).1
  rw [subtract_length h] at hBound
  cases hb : (subtract xs ys borrow).2
  · have hLe : value ys + borrow.toNat ≤ value xs := by
      simp only [hb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hEq
      omega
    simp [hLe]
  · have hLt : value xs < value ys + borrow.toNat := by
      simp only [hb, Bool.toNat_true, Nat.mul_one] at hEq
      omega
    simp [Nat.not_le.mpr hLt]

theorem subtract_value_of_noBorrow {xs ys : List Bool} (h : xs.length = ys.length)
    (borrow : Bool) (hBorrow : (subtract xs ys borrow).2 = false) :
    value (subtract xs ys borrow).1 = value xs - value ys - borrow.toNat := by
  have hEq := subtract_value h borrow
  simp only [hBorrow, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hEq
  omega

variable {K Λ : Type} [DecidableEq K]

private def cvqcPrivate3_writes (saveLeft saveRight output : K) (x y bit : Bool) : List (K × Bool) :=
  [(saveLeft, x), (saveRight, y), (output, bit)]

/-- One step of subtraction reads both operands and writes the original digits and the
difference to scratch stacks. The borrow is encoded by the next program label. -/
def subtractLoop (left right saveLeft saveRight output : K) (again : Bool → Λ)
    (done : Bool → Stmt K Λ) (borrow : Bool) : Stmt K Λ :=
  onPop left (fun x => onPop right (fun y =>
    write (cvqcPrivate3_writes saveLeft saveRight output x y (diff borrow x y))
      (jump (again (nextBorrow borrow x y)))) (done borrow)) (done borrow)

/-- Clear the two consumed operand stacks. -/
def clearInputs (S : Stacks K) (left right : K) : Stacks K :=
  Function.update (Function.update S left []) right []

private theorem cvqcPrivate3_overwrite_deposit (letters : List (K × Bool)) (s : K) (v : List Bool)
    (S : Stacks K) (hLetters : ∀ lt ∈ letters, lt.1 ≠ s) :
    Function.update (deposit letters S) s v = deposit letters (Function.update S s v) := by
  funext k
  by_cases h : k = s
  · subst k
    rw [Function.update_self, deposit_other letters _ _ hLetters, Function.update_self]
  · simp [deposit_apply, h]

private theorem cvqcPrivate3_clear_update (S : Stacks K) (left right : K) (x y : List Bool) :
    clearInputs (Function.update (Function.update S left x) right y) left right =
      clearInputs S left right := by
  funext k
  by_cases hr : k = right
  · simp [clearInputs, hr]
  · by_cases hl : k = left
    · subst k
      simp [clearInputs, hr]
    · simp [clearInputs, hr, hl]

/-- The write trace, in read order. Since each destination is a stack, its final
prefix is the reverse of the corresponding list of operand or result digits. -/
def subtractWrites (saveLeft saveRight output : K) (xs ys : List Bool) (borrow : Bool) :
    List (K × Bool) :=
  (xs.zip (ys.zip (subtract xs ys borrow).1)).flatMap
    (fun (x, y, bit) => cvqcPrivate3_writes saveLeft saveRight output x y bit)

omit [DecidableEq K] in
private theorem cvqcPrivate3_subtractWrites_cons (saveLeft saveRight output : K) (x y : Bool)
    (xs ys : List Bool) (borrow : Bool) :
    subtractWrites saveLeft saveRight output (x :: xs) (y :: ys) borrow =
      cvqcPrivate3_writes saveLeft saveRight output x y (diff borrow x y) ++
        subtractWrites saveLeft saveRight output xs ys (nextBorrow borrow x y) := by
  simp only [subtractWrites, subtract, List.zip_cons_cons, List.flatMap_cons]

omit [DecidableEq K] in
private theorem cvqcPrivate3_writes_avoid (saveLeft saveRight output source : K)
    (hL : saveLeft ≠ source) (hR : saveRight ≠ source) (hO : output ≠ source)
    (x y bit : Bool) :
    ∀ lt ∈ cvqcPrivate3_writes saveLeft saveRight output x y bit, lt.1 ≠ source := by
  intro lt h
  simp [cvqcPrivate3_writes] at h
  rcases h with rfl | rfl | rfl
  exacts [hL, hR, hO]

private def cvqcPrivate3_subtractExecutionAux (program : Λ → Stmt K Λ)
    (left right saveLeft saveRight output : K) (again : Bool → Λ) (done : Bool → Stmt K Λ)
    (hProgram : ∀ b, program (again b) = subtractLoop left right saveLeft saveRight output again done b)
    (hLR : left ≠ right)
    (hLL : saveLeft ≠ left) (hRL : saveRight ≠ left) (hOL : output ≠ left)
    (hLR' : saveLeft ≠ right) (hRR : saveRight ≠ right) (hOR : output ≠ right)
    (xs ys : List Bool) (hLength : xs.length = ys.length) (borrow : Bool)
    (S : Stacks K) (hLeft : S left = xs) (hRight : S right = ys) :
    EvalsToInTime (TM2.step program) (cfg (again borrow) S)
      (some (stepAux (done (subtract xs ys borrow).2) none
        (deposit (subtractWrites saveLeft saveRight output xs ys borrow)
          (clearInputs S left right)))) (xs.length + 1) := by
  induction xs generalizing ys borrow S with
  | nil =>
    cases ys with
    | cons => simp at hLength
    | nil =>
      apply oneStep
      change some (stepAux (program (again borrow)) none S) = _
      rw [hProgram, subtractLoop, stepAux_onPop, hLeft]
      simp only [subtract, subtractWrites, List.zip_nil_left, List.flatMap_nil, deposit, List.foldl_nil]
      have hClear : clearInputs S left right = S := by
        have hL : Function.update S left [] = S := by rw [← hLeft, Function.update_eq_self]
        rw [clearInputs, hL, ← hRight, Function.update_eq_self]
      rw [hClear]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLength
    | cons y ys =>
      have hLength' : xs.length = ys.length := by simpa using hLength
      let letters := cvqcPrivate3_writes saveLeft saveRight output x y (diff borrow x y)
      let S' := deposit letters (Function.update (Function.update S left xs) right ys)
      have hAvoidLeft := cvqcPrivate3_writes_avoid saveLeft saveRight output left hLL hRL hOL x y (diff borrow x y)
      have hAvoidRight := cvqcPrivate3_writes_avoid saveLeft saveRight output right hLR' hRR hOR x y (diff borrow x y)
      have hLeft' : S' left = xs := by
        dsimp only [S']
        rw [deposit_other letters _ _ hAvoidLeft, Function.update_of_ne hLR, Function.update_self]
      have hRight' : S' right = ys := by
        dsimp only [S']
        rw [deposit_other letters _ _ hAvoidRight, Function.update_self]
      have hRun : TM2.step program (cfg (again borrow) S) =
          some (cfg (again (nextBorrow borrow x y)) S') := by
        change some (stepAux (program (again borrow)) none S) = _
        rw [hProgram, subtractLoop, stepAux_onPop, hLeft]
        change some (stepAux (onPop right (fun y =>
          write (cvqcPrivate3_writes saveLeft saveRight output x y (diff borrow x y))
            (jump (again (nextBorrow borrow x y)))) (done borrow)) (some x)
          (Function.update S left xs)) = _
        rw [stepAux_onPop, Function.update_of_ne hLR.symm, hRight]
        change some (stepAux (write letters (jump (again (nextBorrow borrow x y))))
          (some y) (Function.update (Function.update S left xs) right ys)) = _
        rw [stepAux_write, stepAux_jump]
      have hTail := ih ys hLength' (nextBorrow borrow x y) S' hLeft' hRight'
      have hClear : clearInputs S' left right = deposit letters (clearInputs S left right) := by
        dsimp only [S', clearInputs]
        rw [cvqcPrivate3_overwrite_deposit letters left _ _ hAvoidLeft,
          cvqcPrivate3_overwrite_deposit letters right _ _ hAvoidRight]
        exact congrArg (deposit letters) (cvqcPrivate3_clear_update S left right xs ys)
      have hExec := thenRun (oneStep hRun) hTail
      rw [hClear, ← deposit_append] at hExec
      simpa only [letters, subtractWrites, subtract, List.zip_cons_cons, List.flatMap_cons,
        List.length_cons, Nat.add_comm 1] using hExec

/-- A subtraction pass on equal-length operand stacks uses one step per digit and
one final branch on the borrow. The scratch destinations may retain arbitrary tails. -/
def subtractExecution (program : Λ → Stmt K Λ)
    (left right saveLeft saveRight output : K) (again : Bool → Λ) (done : Bool → Stmt K Λ)
    (hProgram : ∀ b, program (again b) = subtractLoop left right saveLeft saveRight output again done b)
    (hLR : left ≠ right)
    (hLL : saveLeft ≠ left) (hRL : saveRight ≠ left) (hOL : output ≠ left)
    (hLR' : saveLeft ≠ right) (hRR : saveRight ≠ right) (hOR : output ≠ right)
    (borrow : Bool) (S : Stacks K) (hLength : (S left).length = (S right).length) :
    EvalsToInTime (TM2.step program) (cfg (again borrow) S)
      (some (stepAux (done (subtract (S left) (S right) borrow).2) none
        (deposit (subtractWrites saveLeft saveRight output (S left) (S right) borrow)
          (clearInputs S left right)))) ((S left).length + 1) :=
  cvqcPrivate3_subtractExecutionAux program left right saveLeft saveRight output again done hProgram hLR
    hLL hRL hOL hLR' hRR hOR (S left) (S right) hLength borrow S rfl rfl

/-- The written digits of one of the three subtraction destinations. -/
theorem subtractWrites_filter (saveLeft saveRight output : K)
    (hLR : saveLeft ≠ saveRight) (hLO : saveLeft ≠ output) (hRO : saveRight ≠ output)
    (xs ys : List Bool) (hLength : xs.length = ys.length) (borrow : Bool) (k : K) :
    ((subtractWrites saveLeft saveRight output xs ys borrow).filterMap
      (fun (target, bit) => if target = k then some bit else none)) =
      if k = saveLeft then xs else if k = saveRight then ys else if k = output then
        (subtract xs ys borrow).1 else [] := by
  induction xs generalizing ys borrow with
  | nil => cases ys <;> simp_all [subtractWrites, subtract]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLength
    | cons y ys =>
      have hTail : xs.length = ys.length := by simpa using hLength
      rw [cvqcPrivate3_subtractWrites_cons, List.filterMap_append, ih ys hTail]
      simp only [subtract]
      by_cases hL : k = saveLeft
      · subst k
        simp [cvqcPrivate3_writes, hLR.symm, hLO.symm]
      · by_cases hR : k = saveRight
        · subst k
          simp [cvqcPrivate3_writes, hLR, hLR.symm, hRO.symm]
        · by_cases hO : k = output
          · subst k
            simp [cvqcPrivate3_writes, hLO, hLO.symm, hRO, hRO.symm]
          · simp [cvqcPrivate3_writes, hL, Ne.symm hL, hR, Ne.symm hR, hO, Ne.symm hO]

/-- A byte transfer reverses its source onto the destination stack. -/
def transferExecution (program : Λ → Stmt K Λ) (source target : K)
    (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source (fun bit => [(target, bit)]) again done)
    (hNe : target ≠ source) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (Function.update (Function.update S source []) target
        ((S source).reverse ++ S target)))) ((S source).length + 1) := by
  have hExec := sweepExecution program source (fun bit => [(target, bit)]) again done
    hProgram (by simpa using hNe) S
  convert hExec using 4
  funext k
  rw [deposit_flatMap_apply]
  by_cases hk : target = k
  · subst k
    simp [hNe]
  · have hEmpty : ((S source).flatMap fun _ => ([] : List Bool)) = [] :=
      List.flatMap_eq_nil_iff.mpr (by simp)
    simp [hk, Ne.symm hk, hEmpty]

/-- Discard all source bits before executing a continuation. -/
def discardExecution (program : Λ → Stmt K Λ) (source : K)
    (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source (fun _ => []) again done) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (Function.update S source []))) ((S source).length + 1) := by
  have hEmpty : ((S source).flatMap fun _ => ([] : List (K × Bool))) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  simpa [hEmpty, deposit] using sweepExecution program source (fun _ => []) again done
    hProgram (by simp) S

end QSampVerif.BinaryTM2

end

section
-- LeanCVQC source module Definitions.QSampVerif_SteaneEncoderCorrectness


/-!
# Semantics of the concatenated Steane encoder

The outer encoder produces a superposition of seven-bit words. Running the
inner encoders separately replaces every basis word by the tensor product
of its seven encoded bits. At each output word, the inner block parities
select at most one outer word. The recursive dual checks determine the
support, and preservation of Born weight fixes the common amplitude.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity CSS PauliBinary
open scoped BigOperators Matrix

open Classical in
private def cvqcPrivate4_basisAmp {n : ℕ} (x : Qubits n) : QState n := fun y => if y = x then 1 else 0

private def cvqcPrivate4_input {n : ℕ} (i : Fin n) (b : Bool) : Qubits n := Function.update (fun _ => false) i b

private noncomputable def cvqcPrivate4_instrLinear {n : ℕ} (g : Instr n) : QState n →ₗ[ℂ] QState n where
  toFun := g.apply
  map_add' f h := by
    funext x
    cases g <;> simp [Instr.apply, apply1, cnotState, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    cases g <;> simp [Instr.apply, apply1, cnotState, smul_eq_mul, mul_left_comm, mul_add]

private noncomputable def cvqcPrivate4_layerLinear {n : ℕ} : List (Instr n) → QState n →ₗ[ℂ] QState n
  | [] => LinearMap.id
  | g :: l => (cvqcPrivate4_layerLinear l).comp (cvqcPrivate4_instrLinear g)

private lemma cvqcPrivate4_layerLinear_apply {n : ℕ} (l : List (Instr n)) (ψ : QState n) :
    cvqcPrivate4_layerLinear l ψ = runLayer l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    exact ih (g.apply ψ)

private noncomputable def cvqcPrivate4_circuitLinear {n : ℕ} : Layered n → QState n →ₗ[ℂ] QState n
  | [] => LinearMap.id
  | l :: c => (cvqcPrivate4_circuitLinear c).comp (cvqcPrivate4_layerLinear l)

private lemma cvqcPrivate4_circuitLinear_apply {n : ℕ} (c : Layered n) (ψ : QState n) :
    cvqcPrivate4_circuitLinear c ψ = runLayered c ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    change cvqcPrivate4_circuitLinear c (cvqcPrivate4_layerLinear l ψ) = runLayered c (runLayer l ψ)
    rw [cvqcPrivate4_layerLinear_apply, ih]

lemma runLayered_smul {n : ℕ} (c : Layered n) (a : ℂ) (ψ : QState n) :
    runLayered c (a • ψ) = a • runLayered c ψ := by
  simp only [← cvqcPrivate4_circuitLinear_apply, map_smul]

private lemma cvqcPrivate4_runLayered_sum {α : Type*} {n : ℕ} (c : Layered n) (s : Finset α) (ψ : α → QState n) :
    runLayered c (∑ x ∈ s, ψ x) = ∑ x ∈ s, runLayered c (ψ x) := by
  simp only [← cvqcPrivate4_circuitLinear_apply, map_sum]

private lemma cvqcPrivate4_runLayered_append {n : ℕ} (c d : Layered n) (ψ : QState n) :
    runLayered (c ++ d) ψ = runLayered d (runLayered c ψ) := by simp [runLayered, List.foldl_append]

private def cvqcPrivate4_blockFactors {v : ℕ} (ψ : Fin 7 → QState (7 ^ v)) : QState (7 ^ (v + 1)) :=
  fun x => ∏ i, ψ i (x ∘ blockWire v i)

private lemma cvqcPrivate4_blockWire_eq {v : ℕ} {i k : Fin 7} {j r : Fin (7 ^ v)}
    (h : blockWire v i j = blockWire v k r) : i = k ∧ j = r := by
  have hPair : (i, j) = (k, r) := finProdFinEquiv.injective (Fin.cast_injective (pow_succ' 7 v).symm h)
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

private lemma cvqcPrivate4_replaceBits_block_other {v : ℕ} (x : Qubits (7 ^ (v + 1))) (y : Qubits (7 ^ v))
    {i k : Fin 7} (h : k ≠ i) : replaceBits (blockWire v i) x y ∘ blockWire v k = x ∘ blockWire v k := by
  funext j
  exact replaceBits_outside (blockWire v i) x y _ fun ⟨r, he⟩ => h (cvqcPrivate4_blockWire_eq he).1.symm

private lemma cvqcPrivate4_replaceBits_block_same {v : ℕ} (x : Qubits (7 ^ (v + 1))) (y : Qubits (7 ^ v))
    (i : Fin 7) : replaceBits (blockWire v i) x y ∘ blockWire v i = y := by
  funext j
  exact replaceBits_inside (blockWire v i) x y j

private lemma cvqcPrivate4_run_blockFactors {v : ℕ} (c : Layered (7 ^ v)) (i : Fin 7) (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (embedCircuit (blockWire v i) c) (cvqcPrivate4_blockFactors ψ) =
      cvqcPrivate4_blockFactors (Function.update ψ i (runLayered c (ψ i))) := by
  classical
  funext x
  let k : ℂ := ∏ j ∈ (Finset.univ : Finset (Fin 7)).erase i, ψ j (x ∘ blockWire v j)
  have hfiber : (fun y => cvqcPrivate4_blockFactors ψ (replaceBits (blockWire v i) x y)) = k • ψ i := by
    funext y
    change (∏ j, ψ j (replaceBits (blockWire v i) x y ∘ blockWire v j)) = k * ψ i y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), cvqcPrivate4_replaceBits_block_same, mul_comm (ψ i y)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [cvqcPrivate4_replaceBits_block_other x y (Finset.ne_of_mem_erase hj)]
  rw [runEmbedded_apply, hfiber, runLayered_smul]
  change k * runLayered c (ψ i) (x ∘ blockWire v i) =
    ∏ j, (Function.update ψ i (runLayered c (ψ i))) j (x ∘ blockWire v j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    mul_comm k]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma cvqcPrivate4_run_blocks {v : ℕ} (s : List (Fin 7)) (hs : s.Nodup) (c : Layered (7 ^ v))
    (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (s.flatMap (fun i => embedCircuit (blockWire v i) c)) (cvqcPrivate4_blockFactors ψ) =
      cvqcPrivate4_blockFactors (fun i => if i ∈ s then runLayered c (ψ i) else ψ i) := by
  induction s generalizing ψ with
  | nil => simp [runLayered]
  | cons j s ih =>
    have hj : j ∉ s := (List.nodup_cons.1 hs).1
    have hs' := (List.nodup_cons.1 hs).2
    rw [List.flatMap_cons, cvqcPrivate4_runLayered_append, cvqcPrivate4_run_blockFactors, ih hs']
    congr 1
    funext i
    by_cases h : i = j
    · subst i
      simp [hj]
    · simp [h]

private lemma cvqcPrivate4_run_each_block {v : ℕ} (c : Layered (7 ^ v)) (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (List.ofFn fun i => embedCircuit (blockWire v i) c).flatten (cvqcPrivate4_blockFactors ψ) =
      cvqcPrivate4_blockFactors (fun i => runLayered c (ψ i)) := by
  let f (i : Fin 7) := embedCircuit (blockWire v i) c
  have h (l : List (Fin 7)) : (l.map f).flatten = l.flatMap f := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  rw [List.ofFn_eq_map, h, cvqcPrivate4_run_blocks _ (List.nodup_finRange 7)]
  simp

def outsideZero {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) : Prop :=
  ∀ j, (¬∃ i, e i = j) → x j = false

noncomputable def onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (ψ : QState n) : QState m :=
  open Classical in fun x => if outsideZero e x then ψ (x ∘ e) else 0

private lemma cvqcPrivate4_outsideZero_replace {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n) :
    outsideZero e (replaceBits e x y) ↔ outsideZero e x := by
  constructor
  · intro h j hj
    rw [← replaceBits_outside e x y j hj]
    exact h j hj
  · intro h j hj
    rw [replaceBits_outside e x y j hj]
    exact h j hj

private lemma cvqcPrivate4_onRegister_input {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) (b : Bool) :
    onRegister e (cvqcPrivate4_basisAmp (cvqcPrivate4_input i b)) = cvqcPrivate4_basisAmp (cvqcPrivate4_input (e i) b) := by
  classical
  funext x
  have hEq : outsideZero e x ∧ x ∘ e = cvqcPrivate4_input i b ↔ x = cvqcPrivate4_input (e i) b := by
    constructor
    · rintro ⟨ho, hi⟩
      funext j
      by_cases hj : ∃ k, e k = j
      · obtain ⟨k, rfl⟩ := hj
        have hk := congrFun hi k
        change x (e k) = cvqcPrivate4_input i b k at hk
        by_cases hki : k = i
        · subst k
          simpa [cvqcPrivate4_input] using hk
        · simpa [cvqcPrivate4_input, Function.update_of_ne hki,
            Function.update_of_ne (fun h => hki (e.injective h))] using hk
      · have hji : j ≠ e i := fun he => hj ⟨i, he.symm⟩
        exact (ho j hj).trans (by simp [cvqcPrivate4_input, hji])
    · rintro rfl
      refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨i, h.symm⟩) _ _, ?_⟩
      funext k
      by_cases hki : k = i
      · subst k
        simp [cvqcPrivate4_input]
      · have he : e k ≠ e i := fun h => hki (e.injective h)
        simp [cvqcPrivate4_input, Function.update_of_ne hki, Function.update_of_ne he]
  unfold onRegister cvqcPrivate4_basisAmp
  by_cases hx : x = cvqcPrivate4_input (e i) b
  · obtain ⟨ho, hi⟩ := hEq.2 hx
    rw [if_pos ho, if_pos hi, if_pos hx]
  · rw [if_neg hx]
    by_cases ho : outsideZero e x
    · rw [if_pos ho, if_neg (fun h => hx (hEq.1 ⟨ho, h⟩))]
    · rw [if_neg ho]

theorem run_onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (ψ : QState n) :
    runLayered (embedCircuit e c) (onRegister e ψ) = onRegister e (runLayered c ψ) := by
  classical
  funext x
  rw [runEmbedded_apply]
  have hFiber : (fun y => onRegister e ψ (replaceBits e x y)) = if outsideZero e x then ψ else 0 := by
    funext y
    by_cases hx : outsideZero e x
    · have he : replaceBits e x y ∘ e = y := funext (replaceBits_inside e x y)
      simp only [onRegister, if_pos hx, if_pos ((cvqcPrivate4_outsideZero_replace e x y).2 hx), he]
    · simp only [onRegister, if_neg hx, if_neg (fun h => hx ((cvqcPrivate4_outsideZero_replace e x y).1 h)), Pi.zero_apply]
  rw [hFiber, onRegister]
  split_ifs
  · rfl
  · simp [← cvqcPrivate4_circuitLinear_apply]

private lemma cvqcPrivate4_blockWire_surjective (v : ℕ) (j : Fin (7 ^ (v + 1))) : ∃ i k, blockWire v i k = j := by
  let e : Fin 7 × Fin (7 ^ v) ≃ Fin (7 ^ (v + 1)) :=
    finProdFinEquiv.trans (Fin.castOrderIso (pow_succ' 7 v).symm).toEquiv
  obtain ⟨⟨i, k⟩, h⟩ := e.surjective j
  exact ⟨i, k, h⟩

private lemma cvqcPrivate4_onRegister_block_basis (v : ℕ) (z : Qubits 7) :
    onRegister (outerWires v) (cvqcPrivate4_basisAmp z) =
      cvqcPrivate4_blockFactors (fun i => cvqcPrivate4_basisAmp (cvqcPrivate4_input (encoderInput v) (z i))) := by
  classical
  funext x
  let a := encoderInput v
  have hNo (i : Fin 7) (j : Fin (7 ^ v)) (hj : j ≠ a) :
      ¬∃ i', outerWires v i' = blockWire v i j := by
    rintro ⟨i', hi'⟩
    exact hj (cvqcPrivate4_blockWire_eq hi').2.symm
  have hCriterion : outsideZero (outerWires v) x ∧ x ∘ outerWires v = z ↔
      ∀ i, x ∘ blockWire v i = cvqcPrivate4_input a (z i) := by
    constructor
    · rintro ⟨ho, hz⟩ i
      funext j
      by_cases hj : j = a
      · subst j
        have hi := congrFun hz i
        change x (blockWire v i a) = z i at hi
        simpa [cvqcPrivate4_input] using hi
      · exact (ho _ (hNo i j hj)).trans (by simp [cvqcPrivate4_input, hj])
    · intro h
      constructor
      · intro j hj
        obtain ⟨i, k, rfl⟩ := cvqcPrivate4_blockWire_surjective v j
        have hk : k ≠ a := fun he => hj ⟨i, by rw [he]; rfl⟩
        have h0 := congrFun (h i) k
        simpa [cvqcPrivate4_input, Function.update_of_ne hk] using h0
      · funext i
        have hi := congrFun (h i) a
        change x (blockWire v i a) = z i
        simpa [cvqcPrivate4_input] using hi
  simp only [onRegister, cvqcPrivate4_basisAmp, cvqcPrivate4_blockFactors, Fintype.prod_ite_zero, Finset.prod_const_one]
  by_cases h : ∀ i, x ∘ blockWire v i = cvqcPrivate4_input a (z i)
  · obtain ⟨ho, hz⟩ := hCriterion.2 h
    rw [if_pos h, if_pos ho, if_pos hz]
  · rw [if_neg h]
    by_cases ho : outsideZero (outerWires v) x
    · rw [if_pos ho, if_neg (fun hz => h (hCriterion.1 ⟨ho, hz⟩))]
    · rw [if_neg ho]

private lemma cvqcPrivate4_onRegister_expansion {n m : ℕ} (e : Fin n ↪ Fin m) (ψ : QState n) :
    onRegister e ψ = ∑ z : Qubits n, ψ z • onRegister e (cvqcPrivate4_basisAmp z) := by
  classical
  funext x
  simp only [onRegister, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : outsideZero e x
  · simp only [if_pos hx, cvqcPrivate4_basisAmp]
    rw [Finset.sum_eq_single (x ∘ e)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · simp [hx]

private lemma cvqcPrivate4_raw_encodedState {n : ℕ} (c : Layered n) (i : Fin n) (b : Bool) :
    (encodedState c i b).ofLp = runLayered c (cvqcPrivate4_basisAmp (cvqcPrivate4_input i b)) := rfl

private lemma cvqcPrivate4_encoded_succ_expansion (v : ℕ) (b : Bool)
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = CSS.logicalState (v + 1) b) :
    (encodedState (encoder (v + 2)) (encoderInput (v + 2)) b).ofLp =
      ∑ z : Qubits 7, (CSS.logicalState 1 b).ofLp z •
        cvqcPrivate4_blockFactors (fun i => (CSS.logicalState (v + 1) (z i)).ofLp) := by
  rw [cvqcPrivate4_raw_encodedState]
  change runLayered (embedCircuit (outerWires (v + 1)) baseEncoder ++
    (List.ofFn fun i => embedCircuit (blockWire (v + 1) i) (encoder (v + 1))).flatten)
    (cvqcPrivate4_basisAmp (cvqcPrivate4_input (outerWires (v + 1) baseInputWire) b)) = _
  rw [cvqcPrivate4_runLayered_append, ← cvqcPrivate4_onRegister_input, run_onRegister, ← cvqcPrivate4_raw_encodedState, baseEncoder_correct,
    cvqcPrivate4_onRegister_expansion, cvqcPrivate4_runLayered_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [runLayered_smul, cvqcPrivate4_onRegister_block_basis, cvqcPrivate4_run_each_block]
  have hFactors : (fun i : Fin 7 =>
      runLayered (encoder (v + 1)) (cvqcPrivate4_basisAmp (cvqcPrivate4_input (encoderInput (v + 1)) (z i)))) =
      (fun i : Fin 7 => (logicalState (v + 1) (z i)).ofLp) := by
    funext i
    rw [← cvqcPrivate4_raw_encodedState, hInner]
  rw [hFactors]

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2

private def cvqcPrivate4_restrictBlock {v : ℕ} (x : cvqcPrivate4_Word (7 ^ (v + 1))) (i : Fin 7) : cvqcPrivate4_Word (7 ^ v) :=
  x ∘ blockWire v i

private def cvqcPrivate4_parityWord {v : ℕ} (x : cvqcPrivate4_Word (7 ^ (v + 1))) : cvqcPrivate4_Word 7 :=
  fun i => ∑ j, cvqcPrivate4_restrictBlock x i j

private lemma cvqcPrivate4_parityWord_bit {v : ℕ} (x : cvqcPrivate4_Word (7 ^ (v + 1))) (i : Fin 7) :
    bitsOfZMod (cvqcPrivate4_parityWord x) i = logicalParity (cvqcPrivate4_restrictBlock x i) := rfl

private lemma cvqcPrivate4_parityWord_parity {v : ℕ} (x : cvqcPrivate4_Word (7 ^ (v + 1))) :
    logicalParity (cvqcPrivate4_parityWord x) = logicalParity x := by
  have h : (∑ i, cvqcPrivate4_parityWord x i) = ∑ j, x j := by
    change (∑ i, ∑ j, x (blockWire v i j)) = _
    rw [← Fintype.sum_prod_type (fun p : Fin 7 × Fin (7 ^ v) => x (blockWire v p.1 p.2))]
    exact Equiv.sum_comp (finProdFinEquiv.trans (Fin.castOrderIso (pow_succ' 7 v).symm).toEquiv) x
  change decide ((∑ i, cvqcPrivate4_parityWord x i) = 1) = decide ((∑ j, x j) = 1)
  rw [h]

private lemma cvqcPrivate4_mem_dual_cast {n m : ℕ} (h : n = m)
    (C : Submodule (ZMod 2) (cvqcPrivate4_Word n)) (x : cvqcPrivate4_Word m) :
    x ∈ binDual (h ▸ C) ↔ (x ∘ Fin.cast h) ∈ binDual C := by
  subst m
  rfl

private lemma cvqcPrivate4_dual_succ_iff (v : ℕ) (x : cvqcPrivate4_Word (7 ^ (v + 1))) :
    x ∈ binDual (checks (v + 1)) ↔ (∀ i, cvqcPrivate4_restrictBlock x i ∈ binDual (checks v)) ∧
      cvqcPrivate4_parityWord x ∈ binDual (checks 1) := by
  rw [checks, cvqcPrivate4_mem_dual_cast, mem_binDual_checks_next_iff]
  change (∀ i, cvqcPrivate4_restrictBlock x i ∈ binDual (checks v)) ∧ cvqcPrivate4_parityWord x ∈ binDual checkSpace ↔ _
  rw [checks_one_eq]

private lemma cvqcPrivate4_encoded_succ_amplitude (v : ℕ) (b : Bool) (x : cvqcPrivate4_Word (7 ^ (v + 2)))
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = logicalState (v + 1) b) :
    (encodedState (encoder (v + 2)) (encoderInput (v + 2)) b).ofLp (bitsOfZMod x) =
      open Classical in if x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b then
        logicalNormalization 1 * logicalNormalization (v + 1) ^ 7 else 0 := by
  classical
  rw [cvqcPrivate4_encoded_succ_expansion v b hInner]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cvqcPrivate4_blockFactors]
  have hRestrict (i : Fin 7) : bitsOfZMod x ∘ blockWire (v + 1) i = bitsOfZMod (cvqcPrivate4_restrictBlock x i) := rfl
  simp_rw [hRestrict, logicalState_amplitude]
  let z := bitsOfZMod (cvqcPrivate4_parityWord x)
  rw [Finset.sum_eq_single z]
  · rw [show z = bitsOfZMod (cvqcPrivate4_parityWord x) from rfl, logicalState_amplitude, cvqcPrivate4_parityWord_parity]
    simp only [← cvqcPrivate4_parityWord_bit x, and_true, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hDual := cvqcPrivate4_dual_succ_iff (v + 1) x
    by_cases hIn : ∀ i, cvqcPrivate4_restrictBlock x i ∈ binDual (checks (v + 1))
    · by_cases hOut : cvqcPrivate4_parityWord x ∈ binDual (checks 1) ∧ logicalParity x = b
      · have hFull : x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b :=
          ⟨hDual.2 ⟨hIn, hOut.1⟩, hOut.2⟩
        rw [if_pos hIn, if_pos hOut, if_pos hFull]
      · have hFull : ¬ (x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b) :=
          fun h => hOut ⟨(hDual.1 h.1).2, h.2⟩
        rw [if_pos hIn, if_neg hOut, if_neg hFull, zero_mul]
    · have hFull : ¬ (x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b) := fun h => hIn (hDual.1 h.1).1
      rw [if_neg hIn, if_neg hFull, mul_zero]
  · intro w _ hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hGuard : ¬ (cvqcPrivate4_restrictBlock x i ∈ binDual (checks (v + 1)) ∧
        logicalParity (cvqcPrivate4_restrictBlock x i) = w i) := by
      intro h
      exact hi (h.2.symm.trans (cvqcPrivate4_parityWord_bit x i).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hGuard), mul_zero]
  · simp

private lemma cvqcPrivate4_encodedState_norm {n : ℕ} (c : Layered n) (i : Fin n) (b : Bool) :
    ‖encodedState c i b‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  change √(∑ x, ‖(encodedState c i b).ofLp x‖ ^ 2) = 1
  rw [cvqcPrivate4_raw_encodedState, runLayered_preserves_born_weight,
    Finset.sum_eq_single (cvqcPrivate4_input i b)]
  · simp [cvqcPrivate4_basisAmp]
  · intro z _ hz
    simp [cvqcPrivate4_basisAmp, hz]
  · simp

private lemma cvqcPrivate4_logicalNormalization_real_pos (v : ℕ) :
    ∃ r : ℝ, 0 < r ∧ logicalNormalization v = (r : ℂ) := by
  have hNonzero : logicalNormalization v ≠ 0 := by
    intro h0
    have hState : logicalState v false = 0 := by
      apply WithLp.ofLp_injective 2
      funext q
      obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ v)).surjective q
      simp [logicalState_amplitude, h0]
    have h := logicalState_norm v false
    simp [hState] at h
  unfold logicalNormalization
  refine ⟨_, lt_of_le_of_ne (by positivity) ?_, rfl⟩
  intro h0
  apply hNonzero
  unfold logicalNormalization
  rw [← h0, Complex.ofReal_zero]

private lemma cvqcPrivate4_encoder_succ_correct (v : ℕ) (b : Bool)
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = logicalState (v + 1) b) :
    encodedState (encoder (v + 2)) (encoderInput (v + 2)) b = logicalState (v + 2) b := by
  obtain ⟨a, ha, hA⟩ := cvqcPrivate4_logicalNormalization_real_pos 1
  obtain ⟨d, hd, hD⟩ := cvqcPrivate4_logicalNormalization_real_pos (v + 1)
  obtain ⟨r, hr, hR⟩ := cvqcPrivate4_logicalNormalization_real_pos (v + 2)
  let scale := a * d ^ 7 / r
  have hScale : (scale : ℂ) * logicalNormalization (v + 2) =
      logicalNormalization 1 * logicalNormalization (v + 1) ^ 7 := by
    rw [hA, hD, hR, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hr.ne']
  have hState : encodedState (encoder (v + 2)) (encoderInput (v + 2)) b =
      (scale : ℂ) • logicalState (v + 2) b := by
    apply WithLp.ofLp_injective 2
    funext q
    obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ (v + 2))).surjective q
    simp only [bitsEquiv_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      cvqcPrivate4_encoded_succ_amplitude v b x hInner, logicalState_amplitude]
    split_ifs
    · exact hScale.symm
    · simp
  have hNorm := cvqcPrivate4_encodedState_norm (encoder (v + 2)) (encoderInput (v + 2)) b
  have hScalePos : 0 ≤ scale := by dsimp [scale]; positivity
  rw [hState, norm_smul, logicalState_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hScalePos] at hNorm
  rw [hState, hNorm, Complex.ofReal_one, one_smul]

/-- The explicit concatenated Clifford circuit prepares the normalized logical state at every
positive depth. -/
lemma encoder_correct (v : ℕ) (hv : 1 ≤ v) (b : Bool) :
    encodedState (encoder v) (encoderInput v) b = logicalState v b := by
  have h : ∀ (k : ℕ) (b : Bool),
      encodedState (encoder (k + 1)) (encoderInput (k + 1)) b = logicalState (k + 1) b := by
    intro k
    induction k with
    | zero => exact baseEncoder_correct
    | succ k ih => exact fun b => cvqcPrivate4_encoder_succ_correct k b ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  exact h k b

end QSampVerif.Steane

end

section
-- LeanCVQC source module Definitions.QSampVerif_ExtendedPauli


set_option autoImplicit false

namespace QSampVerif

/-- Local normal-form exponents in the extended Pauli group of Holler–Natarajan. -/
structure ExtendedPauliLetter where
  x : Bool
  g : Bool
  z : Bool
  deriving DecidableEq, Fintype

namespace ExtendedPauliLetter

def identity : ExtendedPauliLetter := ⟨false, false, false⟩

def product (a b : ExtendedPauliLetter) : ExtendedPauliLetter :=
  ⟨xor a.x b.x, xor a.g b.g, xor (xor a.z b.z) (a.g && b.x)⟩

def inverse (a : ExtendedPauliLetter) : ExtendedPauliLetter :=
  ⟨a.x, a.g, xor a.z (a.g && a.x)⟩

/-- The central phase accumulated when commuting the right-hand letters into
the order X, G, Z. The generator ω has order four. -/
def phaseTwist (a b : ExtendedPauliLetter) : ZMod 4 :=
  (2 * (a.z && b.x).toNat + 2 * (a.z && b.g).toNat +
    3 * (a.g && b.x).toNat + 2 * (a.g && b.x && b.g).toNat : ℕ)

theorem product_assoc (a b c : ExtendedPauliLetter) :
    product (product a b) c = product a (product b c) := by decide +revert

theorem product_identity (a : ExtendedPauliLetter) : product a identity = a := by decide +revert

theorem identity_product (a : ExtendedPauliLetter) : product identity a = a := by decide +revert

theorem inverse_product (a : ExtendedPauliLetter) : product a.inverse a = identity := by decide +revert

theorem phaseTwist_assoc (a b c : ExtendedPauliLetter) :
    phaseTwist a b + phaseTwist (product a b) c =
      phaseTwist b c + phaseTwist a (product b c) := by decide +revert

theorem phaseTwist_identity (a : ExtendedPauliLetter) : phaseTwist a identity = 0 := by decide +revert

theorem identity_phaseTwist (a : ExtendedPauliLetter) : phaseTwist identity a = 0 := by decide +revert

end ExtendedPauliLetter

/-- The extended Pauli group, in the canonical word `ω^p X(a) G(b) Z(c)`. -/
@[ext] structure ExtendedPauli (n : ℕ) where
  phase : ZMod 4
  word : Fin n → ExtendedPauliLetter
  deriving DecidableEq, Fintype

namespace ExtendedPauli

open ExtendedPauliLetter

instance {n : ℕ} : One (ExtendedPauli n) := ⟨⟨0, fun _ => identity⟩⟩

instance {n : ℕ} : Mul (ExtendedPauli n) where
  mul a b := ⟨a.phase + b.phase + ∑ i, phaseTwist (a.word i) (b.word i),
    fun i => product (a.word i) (b.word i)⟩

instance {n : ℕ} : Inv (ExtendedPauli n) where
  inv a := ⟨-(a.phase + ∑ i, phaseTwist ((a.word i).inverse) (a.word i)),
    fun i => (a.word i).inverse⟩

theorem card (n : ℕ) : Fintype.card (ExtendedPauli n) = 4 * 8 ^ n := by
  let e : ExtendedPauli n ≃ ZMod 4 × (Fin n → ExtendedPauliLetter) :=
    { toFun := fun a => (a.phase, a.word), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun a => by cases a; rfl, right_inv := fun p => by cases p; rfl }
  have hLetter : Fintype.card ExtendedPauliLetter = 8 := by decide
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, hLetter]

instance {n : ℕ} : Group (ExtendedPauli n) where
  mul_assoc a b c := by
    apply ExtendedPauli.ext
    · have hTwist :
          (∑ i, phaseTwist (a.word i) (b.word i)) +
            (∑ i, phaseTwist (product (a.word i) (b.word i)) (c.word i)) =
          (∑ i, phaseTwist (b.word i) (c.word i)) +
            (∑ i, phaseTwist (a.word i) (product (b.word i) (c.word i))) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => phaseTwist_assoc _ _ _
      change (a.phase + b.phase + ∑ i, phaseTwist (a.word i) (b.word i)) + c.phase +
          (∑ i, phaseTwist (product (a.word i) (b.word i)) (c.word i)) =
        a.phase + (b.phase + c.phase + ∑ i, phaseTwist (b.word i) (c.word i)) +
          (∑ i, phaseTwist (a.word i) (product (b.word i) (c.word i)))
      calc
        _ = a.phase + b.phase + c.phase +
            ((∑ i, phaseTwist (a.word i) (b.word i)) +
              ∑ i, phaseTwist (product (a.word i) (b.word i)) (c.word i)) := by abel
        _ = _ := by rw [hTwist]; abel
    · funext i
      exact product_assoc _ _ _
  one_mul a := by
    apply ExtendedPauli.ext
    · change 0 + a.phase + ∑ i, phaseTwist identity (a.word i) = a.phase
      simp only [identity_phaseTwist, Finset.sum_const_zero, zero_add, add_zero]
    · funext i
      exact identity_product _
  mul_one a := by
    apply ExtendedPauli.ext
    · change a.phase + 0 + ∑ i, phaseTwist (a.word i) identity = a.phase
      simp only [phaseTwist_identity, Finset.sum_const_zero, add_zero]
    · funext i
      exact product_identity _
  inv_mul_cancel a := by
    apply ExtendedPauli.ext
    · change -(a.phase + ∑ i, phaseTwist ((a.word i).inverse) (a.word i)) +
        a.phase + (∑ i, phaseTwist ((a.word i).inverse) (a.word i)) = 0
      abel
    · funext i
      exact inverse_product _

/-- A central phase, one of the four possible powers of the distinguished generator. -/
def central (n : ℕ) (p : ZMod 4) : ExtendedPauli n := ⟨p, fun _ => identity⟩

def xWord {n : ℕ} (a : Fin n → Bool) : ExtendedPauli n := ⟨0, fun i => ⟨a i, false, false⟩⟩
def gWord {n : ℕ} (a : Fin n → Bool) : ExtendedPauli n := ⟨0, fun i => ⟨false, a i, false⟩⟩
def zWord {n : ℕ} (a : Fin n → Bool) : ExtendedPauli n := ⟨0, fun i => ⟨false, false, a i⟩⟩

@[simp] theorem mul_phase {n : ℕ} (A B : ExtendedPauli n) :
    (A * B).phase = A.phase + B.phase + ∑ i, phaseTwist (A.word i) (B.word i) := rfl

@[simp] theorem mul_word {n : ℕ} (A B : ExtendedPauli n) (i : Fin n) :
    (A * B).word i = product (A.word i) (B.word i) := rfl

theorem central_commutes {n : ℕ} (p : ZMod 4) (A : ExtendedPauli n) :
    central n p * A = A * central n p := by
  apply ExtendedPauli.ext
  · change p + A.phase + (∑ i, phaseTwist identity (A.word i)) =
      A.phase + p + (∑ i, phaseTwist (A.word i) identity)
    simp only [identity_phaseTwist, phaseTwist_identity, Finset.sum_const_zero, add_zero, add_comm]
  · funext i
    exact (identity_product _).trans (product_identity _).symm

theorem central_mul {n : ℕ} (p q : ZMod 4) : central n p * central n q = central n (p + q) := by
  apply ExtendedPauli.ext
  · change p + q + (∑ _i : Fin n, phaseTwist identity identity) = p + q
    simp only [identity_phaseTwist, Finset.sum_const_zero, add_zero]
  · funext i
    rfl

theorem xWord_mul {n : ℕ} (a b : Fin n → Bool) :
    xWord a * xWord b = xWord (fun i => xor (a i) (b i)) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, xWord, phaseTwist]
  · funext i
    simp [mul_word, xWord, product]

theorem gWord_mul {n : ℕ} (a b : Fin n → Bool) :
    gWord a * gWord b = gWord (fun i => xor (a i) (b i)) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, gWord, phaseTwist]
  · funext i
    simp [mul_word, gWord, product]

theorem zWord_mul {n : ℕ} (a b : Fin n → Bool) :
    zWord a * zWord b = zWord (fun i => xor (a i) (b i)) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, zWord, phaseTwist]
  · funext i
    simp [mul_word, zWord, product]

theorem zWord_mul_xWord {n : ℕ} (a b : Fin n → Bool) :
    zWord a * xWord b = central n (∑ i, (2 * (a i && b i).toNat : ℕ)) * (xWord b * zWord a) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, mul_word, zWord, xWord, central, identity, phaseTwist]
  · funext i
    simp [mul_word, zWord, xWord, central, identity, product]

theorem zWord_mul_gWord {n : ℕ} (a b : Fin n → Bool) :
    zWord a * gWord b = central n (∑ i, (2 * (a i && b i).toNat : ℕ)) * (gWord b * zWord a) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, mul_word, zWord, gWord, central, identity, phaseTwist]
  · funext i
    simp [mul_word, zWord, gWord, central, identity, product]

/-- The conjugation identity distinguishing the extended Pauli group from the
ordinary one, with the phase equal to the overlap size modulo four. -/
theorem gWord_conjugates_xWord {n : ℕ} (a b : Fin n → Bool) :
    gWord a * xWord b * gWord a =
      central n (∑ i, ((a i && b i).toNat : ZMod 4)) *
        (xWord b * zWord fun i => a i && b i) := by
  have hPhase (x y : Bool) :
      phaseTwist ⟨false, x, false⟩ ⟨y, false, false⟩ +
        phaseTwist (product ⟨false, x, false⟩ ⟨y, false, false⟩) ⟨false, x, false⟩ =
          ((x && y).toNat : ZMod 4) := by decide +revert
  have hWord (x y : Bool) :
      product (product ⟨false, x, false⟩ ⟨y, false, false⟩) ⟨false, x, false⟩ =
        product ⟨y, false, false⟩ ⟨false, false, x && y⟩ := by decide +revert
  apply ExtendedPauli.ext
  · simp only [mul_phase, mul_word, gWord, xWord, zWord, central, zero_add, add_zero, identity_phaseTwist,
      Finset.sum_const_zero, ← Finset.sum_add_distrib, hPhase]
    simp [phaseTwist]
  · funext i
    simp only [mul_word, central, gWord, xWord, zWord, identity_product]
    exact hWord _ _

/-- Every encoded element is represented by exactly its three unphased words and
its one central phase. The data representation gives uniqueness directly. -/
theorem normalForm {n : ℕ} (A : ExtendedPauli n) :
    central n A.phase * xWord (fun i => (A.word i).x) *
      gWord (fun i => (A.word i).g) * zWord (fun i => (A.word i).z) = A := by
  apply ExtendedPauli.ext
  · change A.phase + 0 + (∑ i, phaseTwist identity ⟨(A.word i).x, false, false⟩) + 0 +
      (∑ i, phaseTwist (product identity ⟨(A.word i).x, false, false⟩) ⟨false, (A.word i).g, false⟩) +
      0 + (∑ i, phaseTwist (product (product identity ⟨(A.word i).x, false, false⟩)
        ⟨false, (A.word i).g, false⟩) ⟨false, false, (A.word i).z⟩) = A.phase
    simp [identity, phaseTwist, product]
  · funext i
    change product (product (product identity ⟨(A.word i).x, false, false⟩) ⟨false, (A.word i).g, false⟩)
      ⟨false, false, (A.word i).z⟩ = A.word i
    rcases A.word i with ⟨x, g, z⟩
    simp [identity, product]

end ExtendedPauli

end QSampVerif

end

section
-- LeanCVQC source module Solutions.Sol_QSampVerif_lemma_4_3



set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif
open QAlgorithms
open scoped Matrix Kronecker

lemma gateT_four : gateT ^ 4 = pauliZ := by
  rw [gateT,Matrix.diagonal_pow]
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext b
  cases b
  · simp [pauliZ]
  · change Complex.exp (Complex.I * Real.pi / 4) ^ 4 = -1
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 1 <;> ring

lemma gateT_eight : gateT ^ 8 = 1 := by
  have hZ : pauliZ ^ 2 = 1 := by
    rw [pauliZ,Matrix.diagonal_pow]
    ext a b
    cases a <;> cases b <;> simp
  calc
    gateT ^ 8 = (gateT ^ 4) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [gateT_four,hZ]

lemma gateT_add_four (t : ZMod 8) : gateT ^ (t + 4).val = gateT ^ t.val * pauliZ := by
  have hval : (t + 4).val = (t.val + 4) % 8 := by
    simpa only [show (4 : ZMod 8).val = 4 from rfl] using ZMod.val_add t (4 : ZMod 8)
  rw [hval,← pow_eq_pow_mod (t.val + 4) gateT_eight,pow_add,gateT_four]

lemma padXT_add_four (x : ZMod 2) (t : ZMod 8) :
    padXT x (t + 4) = padXT x t * pauliZ := by
  simp only [padXT,gateT_add_four,Matrix.mul_assoc]

theorem pad_update (x₁ x₂ : ZMod 2) (t₁ t₂ : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (padXT x₁ t₁ ⊗ₖ padXT x₂ t₂) * controlled pauliZ =
        ω • (controlled pauliZ *
          (padXT (updateCZ x₁ t₁ x₂ t₂).1 (updateCZ x₁ t₁ x₂ t₂).2.1 ⊗ₖ
            padXT (updateCZ x₁ t₁ x₂ t₂).2.2.1 (updateCZ x₁ t₁ x₂ t₂).2.2.2)) := by
  refine ⟨if (x₁ = 1 ∧ x₂ = 1) then -1 else 1,?_,?_⟩
  · split_ifs <;> simp
  · have two_cases (x : ZMod 2) : x=0 ∨ x=1 := by
      have H : x.val=0 ∨ x.val=1 := by have := x.val_lt; omega
      rcases H with H | H
      · left; exact ZMod.val_injective 2 (by simpa using H)
      · right
        apply ZMod.val_injective 2
        change x.val=1
        exact H
    rcases two_cases x₁ with rfl | rfl <;> rcases two_cases x₂ with rfl | rfl
    all_goals
      simp only [updateCZ]
      simp only [ZMod.val_zero,ZMod.val_one,Nat.cast_zero,Nat.cast_one,mul_zero,
        mul_one,add_zero,padXT_add_four]
      ext p q
      rcases p with ⟨a,b⟩
      rcases q with ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [padXT,gateT,Matrix.diagonal_pow,controlled,pauliZ,pauliX,
          ZMod.val_one,ZMod.val_zero,
          Matrix.mul_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,Fintype.sum_bool,
          Matrix.one_apply]

end QSampVerif

open QSampVerif
open QAlgorithms
open scoped Matrix
open scoped Kronecker

theorem VerifiedMilestones.lemma_4_3 (x₁ x₂ : ZMod 2) (t₁ t₂ : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (padXT x₁ t₁ ⊗ₖ padXT x₂ t₂) * controlled pauliZ =
        ω • (controlled pauliZ *
          (padXT (updateCZ x₁ t₁ x₂ t₂).1 (updateCZ x₁ t₁ x₂ t₂).2.1 ⊗ₖ
            padXT (updateCZ x₁ t₁ x₂ t₂).2.2.1 (updateCZ x₁ t₁ x₂ t₂).2.2.2))  := QSampVerif.pad_update x₁ x₂ t₁ t₂

end

section
-- LeanCVQC source module Definitions.QSampVerif_SteaneCompiler


/-!
# Executable serialization of the Steane encoder

The serializer traverses the seven-way concatenation tree in preorder.
Each node writes the base gates at its seven block input indices. The
index formula allows the traversal to use ordinary natural numbers. The
serialization theorem checks the result against the published wire,
layer, and tuple encodings.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity

private lemma cvqcPrivate7_blockWire_index (v : ℕ) (i : Fin 7) (j : Fin (7 ^ v)) :
    (blockWire v i j).val = i.val * 7 ^ v + j.val := by
  change j.val + 7 ^ v * i.val = _
  rw [Nat.mul_comm, Nat.add_comm]

/-- The input wire in a block of `7^v` wires has index `(7^v - 1) / 3`. -/
lemma encoderInput_index (v : ℕ) : (encoderInput v).val = (7 ^ v - 1) / 3 := by
  have h : ∀ v, 3 * (encoderInput v).val + 1 = 7 ^ v := by
    intro v
    induction v with
    | zero => decide
    | succ v ih =>
      cases v with
      | zero => decide
      | succ v =>
        rw [encoderInput, cvqcPrivate7_blockWire_index]
        change 3 * (2 * 7 ^ (v + 1) + (encoderInput (v + 1)).val) + 1 = 7 ^ (v + 1 + 1)
        rw [pow_succ 7 (v + 1)]
        omega
  have hv := h v
  omega

private def cvqcPrivate7_emitInstr {n : ℕ} (wire : Fin n → ℕ) : Instr n → Str
  | .h i => encNat 0 ++ encNat (wire i)
  | .s i => encNat 1 ++ encNat (wire i)
  | .t i => encNat 2 ++ encNat (wire i)
  | .x i => encNat 3 ++ encNat (wire i)
  | .cnot i j _ => encNat 4 ++ encNat (wire i) ++ encNat (wire j)

private def cvqcPrivate7_emitLayer {n : ℕ} (wire : Fin n → ℕ) (l : List (Instr n)) : Str :=
  encStr (l.map (cvqcPrivate7_emitInstr wire))

private def cvqcPrivate7_emitBody {n : ℕ} (wire : Fin n → ℕ) (c : Layered n) : Str :=
  c.flatMap (cvqcPrivate7_emitLayer wire)

private lemma cvqcPrivate7_emitInstr_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m) (g : Instr n) :
    cvqcPrivate7_emitInstr wire (embedInstr e g) = cvqcPrivate7_emitInstr (wire ∘ e) g := by
  cases g <;> rfl

private lemma cvqcPrivate7_emitLayer_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m)
    (l : List (Instr n)) : cvqcPrivate7_emitLayer wire (l.map (embedInstr e)) = cvqcPrivate7_emitLayer (wire ∘ e) l := by
  simp [cvqcPrivate7_emitLayer, List.map_map, Function.comp_def, cvqcPrivate7_emitInstr_embed]

private lemma cvqcPrivate7_emitBody_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m) (c : Layered n) :
    cvqcPrivate7_emitBody wire (embedCircuit e c) = cvqcPrivate7_emitBody (wire ∘ e) c := by
  simp [cvqcPrivate7_emitBody, embedCircuit, List.flatMap_map, Function.comp_def, cvqcPrivate7_emitLayer_embed]

private lemma cvqcPrivate7_emitBody_append {n : ℕ} (wire : Fin n → ℕ) (c d : Layered n) :
    cvqcPrivate7_emitBody wire (c ++ d) = cvqcPrivate7_emitBody wire c ++ cvqcPrivate7_emitBody wire d := List.flatMap_append

private lemma cvqcPrivate7_emitBody_flatten {n : ℕ} (wire : Fin n → ℕ) (cs : List (Layered n)) :
    cvqcPrivate7_emitBody wire cs.flatten = (cs.map (cvqcPrivate7_emitBody wire)).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatten_cons, cvqcPrivate7_emitBody_append, ih, List.map_cons]

/-- Serialize the layers of one block in preorder. Its width is `7^v` and its first wire has
index `offset`. The output contains the layer bodies and leaves the layer count to the caller. -/
def compileBody : ℕ → ℕ → Str
  | 0, _ => []
  | v + 1, offset =>
      let stride := 7 ^ v
      let shift := (stride - 1) / 3
      cvqcPrivate7_emitBody (fun i => offset + i.val * stride + shift) baseEncoder ++
        (List.ofFn fun i : Fin 7 => compileBody v (offset + i.val * stride)).flatten

private lemma cvqcPrivate7_compileBody_emit (v offset : ℕ) :
    compileBody v offset = cvqcPrivate7_emitBody (fun i => offset + i.val) (encoder v) := by
  induction v generalizing offset with
  | zero => rfl
  | succ v ih =>
    cases v with
    | zero =>
      simp [compileBody, encoder, cvqcPrivate7_emitBody]
    | succ v =>
      have hWire (i : Fin 7) : (outerWires (v + 1) i).val =
          i.val * 7 ^ (v + 1) + (7 ^ (v + 1) - 1) / 3 := by
        change (blockWire (v + 1) i (encoderInput (v + 1))).val = _
        rw [cvqcPrivate7_blockWire_index, encoderInput_index]
      rw [compileBody, encoder]
      simp only [cvqcPrivate7_emitBody_append, cvqcPrivate7_emitBody_flatten, cvqcPrivate7_emitBody_embed, List.map_ofFn,
        Function.comp_def, cvqcPrivate7_blockWire_index, hWire, ih, Nat.add_assoc]

private lemma cvqcPrivate7_baseEncoder_length : baseEncoder.length = 18 := by decide

/-- Every internal node contributes eighteen singleton layers, for `3 * (7^v - 1)` layers. -/
lemma encoder_length (v : ℕ) : (encoder v).length = 3 * (7 ^ v - 1) := by
  have h : ∀ v, (encoder v).length + 3 = 3 * 7 ^ v := by
    intro v
    induction v with
    | zero => decide
    | succ v ih =>
      cases v with
      | zero => decide
      | succ v =>
        simp only [encoder, List.length_append, embedCircuit, List.length_map, cvqcPrivate7_baseEncoder_length,
          List.length_flatten, List.map_ofFn, Function.comp_def, List.ofFn_const, List.sum_replicate]
        rw [pow_succ 7 (v + 1)]
        simp only [nsmul_eq_mul]
        omega
  have hv := h v
  omega

/-- The executable serializer determines the number of seven-qubit concatenations from the
input length and writes the two fields expected by the published circuit syntax. -/
def compileEncoder (s : Str) : Str :=
  let v := Nat.log 7 s.length
  let n := 7 ^ v
  tup [unary ((n - 1) / 3), encNat (3 * (n - 1)) ++ compileBody v 0]

/-- On the advertised unary input, the serializer produces exactly the published circuit code. -/
lemma compileEncoder_correct (v : ℕ) :
    compileEncoder (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  simp only [compileEncoder, unary, List.length_replicate, Nat.log_pow (by decide : 1 < 7),
    encoderInput_index, cvqcPrivate7_compileBody_emit, zero_add, encCirc, encStr, List.length_map, encoder_length]
  rfl

private lemma cvqcPrivate7_encInstr_length {n : ℕ} (g : Instr n) : (encInstr g).length ≤ 2 * n + 7 := by
  cases g with
  | h i | s i | t i | x i =>
    have hi := i.isLt
    simp [encInstr, encNat]; omega
  | cnot i j _ =>
    have hi := i.isLt
    have hj := j.isLt
    simp [encInstr, encNat]; omega

private lemma cvqcPrivate7_flatMap_length_bound {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private lemma cvqcPrivate7_encLayer_length {n : ℕ} (l : List (Instr n)) :
    (encLayer l).length ≤ 1 + (2 * n + 8) * l.length := by
  have h := cvqcPrivate7_flatMap_length_bound l encInstr (2 * n + 7) (fun g _ => cvqcPrivate7_encInstr_length g)
  simp only [encLayer, encStr, encNat, List.length_map, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  change (l.length + 1) + (l.flatMap encInstr).length ≤ _
  rw [show (2 * n + 8) * l.length = l.length * (2 * n + 7) + l.length by ring]
  omega

private lemma cvqcPrivate7_encCirc_length {n : ℕ} (c : Layered n) :
    (encCirc c).length ≤ 1 + 2 * c.length + (2 * n + 8) * numInstr c := by
  have hBody : (c.flatMap encLayer).length ≤ c.length + (2 * n + 8) * numInstr c := by
    induction c with
    | nil => simp [numInstr]
    | cons l c ih =>
      have hl := cvqcPrivate7_encLayer_length l
      simp only [List.flatMap_cons, List.length_append, List.length_cons, numInstr, List.map_cons,
        List.sum_cons, Nat.mul_add] at *
      omega
  simp only [encCirc, encStr, encNat, List.length_map, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  change (c.length + 1) + (c.flatMap encLayer).length ≤ _
  omega

private lemma cvqcPrivate7_numInstr_append {n : ℕ} (c d : Layered n) :
    numInstr (c ++ d) = numInstr c + numInstr d := by simp [numInstr]

private lemma cvqcPrivate7_numInstr_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    numInstr (embedCircuit e c) = numInstr c := by
  simp [numInstr, embedCircuit, List.map_map, Function.comp_def]

private lemma cvqcPrivate7_numInstr_flatten {n : ℕ} (c : List (Layered n)) :
    numInstr c.flatten = (c.map numInstr).sum := by
  induction c with
  | nil => rfl
  | cons a c ih => simp [List.flatten_cons, cvqcPrivate7_numInstr_append, ih]

/-- The number of gates equals the number of layers because each layer has one gate. -/
lemma encoder_numInstr (v : ℕ) : numInstr (encoder v) = (encoder v).length := by
  induction v with
  | zero => decide
  | succ v ih =>
    cases v with
    | zero => decide
    | succ v =>
      have hb : numInstr baseEncoder = baseEncoder.length := by decide
      have hLen {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
          (embedCircuit e c).length = c.length := by simp [embedCircuit]
      rw [encoder]
      simp only [cvqcPrivate7_numInstr_append, cvqcPrivate7_numInstr_flatten, List.length_append, List.length_flatten,
        List.map_ofFn, Function.comp_def, cvqcPrivate7_numInstr_embed, ih, hb, hLen]

private lemma cvqcPrivate7_selfDelim_length (x : Str) : (selfDelim x).length = 2 * x.length + 1 := by
  have h : (x.flatMap (fun b => [true, b])).length = 2 * x.length := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [ih, Nat.mul_succ]
  simp [selfDelim, h]

/-- Includes all layer headers, unary wire indices, and both self-delimiting fields. -/
lemma compileEncoder_length (s : Str) : (compileEncoder s).length ≤ 100 * (s.length + 1) ^ 2 := by
  let v := Nat.log 7 s.length
  let n := 7 ^ v
  let t := s.length + 1
  have hCompile : compileEncoder s = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
    simp only [compileEncoder, v, encoderInput_index, cvqcPrivate7_compileBody_emit, zero_add, encCirc, encStr,
      List.length_map, encoder_length]
    rfl
  have ht : 1 ≤ t := by simp [t]
  have hn : n ≤ t := by
    by_cases h : s.length = 0
    · simp [n, v, t, h]
    · exact (Nat.pow_log_le_self 7 h).trans (by omega)
  have hWire : (encoderInput v).val ≤ t := (encoderInput v).isLt.le.trans hn
  have hLayers : (encoder v).length ≤ 3 * t := by
    rw [encoder_length]
    change 3 * (n - 1) ≤ 3 * t
    omega
  have hGate : (2 * n + 8) * numInstr (encoder v) ≤ (2 * t + 8) * (3 * t) := by
    rw [encoder_numInstr]
    exact Nat.mul_le_mul (by omega) hLayers
  have hc : (encCirc (encoder v)).length ≤ 1 + 2 * (encoder v).length +
      (2 * n + 8) * numInstr (encoder v) := cvqcPrivate7_encCirc_length _
  have hCode : (encCirc (encoder v)).length ≤ 1 + 6 * t + (2 * t + 8) * (3 * t) :=
    hc.trans (by omega)
  rw [hCompile]
  simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    cvqcPrivate7_selfDelim_length, unary, List.length_replicate]
  change 2 * (encoderInput v).val + 1 + (2 * (encCirc (encoder v)).length + 1) ≤ 100 * t ^ 2
  have ht_sq : t ≤ t ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left t ht
  nlinarith

end QSampVerif.Steane

end


