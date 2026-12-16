-- Prove2me | Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
-- name    : CVQC_StatePreparation_bdff5b77db
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:14:07.698131+00:00
-- url     : https://prove2.me/theorems/8c2014cb-7a71-59e1-9dd4-255add63fbe4
-- title:
--   Hadamard and nonlocality test inputs and source sampling
-- statement:
--   - **HN Test Leaves.** Uniform and mixed measurement questions have separate labels, including the case where a mixed string happens to be constant.
--   - **Source Bank.** The nine-qubit source basis of Section 12, parameterized by the number of extracted qubits so that each tag or computation register uses the same one-site projector.
--   - **HN Test Sampler.** Independent randomness for all of Protocol 4. Unused coordinates of the randomness do not alter its question distribution.
--   - **Source Gate Records.** A normalized source record consists of its opcode and two unary operands. The second operand is zero for a single-wire instruction.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNTestLeaves](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNTestLeaves.lean), [Lem_QSampVerif_SourceBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceBank.lean), [Lem_QSampVerif_HNTestSampler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNTestSampler.lean), [Lem_QSampVerif_SourceGateRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceGateRecords.lean), [Lem_QSampVerif_HNTestCoins](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNTestCoins.lean), [Lem_QSampVerif_HNMeasurementAxes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMeasurementAxes.lean), [Lem_QSampVerif_HNNativeBasisMeasurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeBasisMeasurement.lean), [Lem_QSampVerif_HNNativeBellMeasurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeBellMeasurement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNTestLeaves.lean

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

import Definitions.hex_67.hex_3b.Def_QSampVerif_tup
import Definitions.hex_2a.hex_7f.Def_QAlgorithms_Defs_Complexity
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNTestLeaves


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

abbrev Axis := Fin 5

def X : Axis := 0
def Y : Axis := 1
def Z : Axis := 2
def F : Axis := 3
def G : Axis := 4

/-- Uniform and mixed measurement questions have separate labels, including the
case where a mixed string happens to be constant. -/
inductive Basis (n : ℕ) where
  | pure (axis : Axis)
  | mixed (axes : Fin n → Axis)
  deriving DecidableEq

abbrev ParityLabel (n : ℕ) := Basis n × Qubits n

/-- The small observables that can enter a magic-square instance. The auxiliary
conjugation observables include the input label on which their definition depends. -/
inductive Small (n : ℕ) where
  | parity (label : ParityLabel n)
  | conjugate (a b : ParityLabel n)
  | productX (r : ParityLabel n)
  | auxiliaryX
  | auxiliaryZ
  deriving DecidableEq

inductive Observable (n : ℕ) where
  | small (q : Small n)
  | magic (a b : Small n) (row column : Fin 3)
  deriving DecidableEq

inductive Question (n : ℕ) where
  | basis (q : Basis n)
  | small (q : Observable n)
  | joint (qs : List (Observable n))
  | bell (shifted : Bool)
  deriving DecidableEq

def bellCount (n : ℕ) (shifted : Bool) : ℕ := (n - shifted.toNat) / 2

def Question.answerBits {n : ℕ} : Question n → ℕ
  | .basis _ => n
  | .small _ => 1
  | .joint qs => qs.length
  | .bell shifted => 2 * bellCount n shifted

def Question.jointSize {n : ℕ} : Question n → ℕ
  | .joint qs => qs.length
  | _ => 0

def basisCode {n : ℕ} : Basis n → Str
  | .pure w => tup [[false], unary w.val]
  | .mixed w => tup [[true], tup (List.ofFn fun i => unary (w i).val)]

def parityCode {n : ℕ} (q : ParityLabel n) : Str :=
  tup [basisCode q.1, List.ofFn q.2]

def smallCode {n : ℕ} : Small n → Str
  | .parity q => tup [unary 0, parityCode q]
  | .conjugate a b => tup [unary 1, parityCode a, parityCode b]
  | .productX r => tup [unary 2, parityCode r]
  | .auxiliaryX => tup [unary 3]
  | .auxiliaryZ => tup [unary 4]

def observableCode {n : ℕ} : Observable n → Str
  | .small q => tup [[false], smallCode q]
  | .magic a b r c => tup [[true], smallCode a, smallCode b, unary r.val, unary c.val]

/-- The public encoding contains only the measurement question itself. -/
def Question.code {n : ℕ} : Question n → Str
  | .basis q => tup [unary 0, basisCode q]
  | .small q => tup [unary 1, observableCode q]
  | .joint qs => tup [unary 2, tup (qs.map observableCode)]
  | .bell shifted => tup [unary 3, [shifted]]

private theorem cvqcPrivate1_tuple_length (fields : List Str) :
    (tup fields).length = 2 * (fields.map List.length).sum + fields.length := by
  induction fields with
  | nil => rfl
  | cons h t ih =>
    change (selfDelim h ++ tup t).length = _
    simp only [List.length_append, selfDelim_length, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem cvqcPrivate1_tuple_length_le (fields : List Str) (size : ℕ)
    (h : ∀ field ∈ fields, List.length field ≤ size) :
    (tup fields).length ≤ (2 * size + 1) * fields.length := by
  induction fields with
  | nil => simp [tup]
  | cons a fields ih =>
    have ha := h a (by simp)
    have ht := ih fun f hm => h f (List.mem_cons_of_mem a hm)
    change (selfDelim a ++ tup fields).length ≤ _
    simp only [List.length_append, selfDelim_length, List.length_cons, Nat.mul_succ]
    omega

private theorem cvqcPrivate1_basisCode_length_le {n : ℕ} (q : Basis n) :
    (basisCode q).length ≤ 18 * n + 12 := by
  cases q with
  | pure w =>
    have hw := w.isLt
    simp only [basisCode, cvqcPrivate1_tuple_length, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, unary, List.length_replicate]
    omega
  | mixed w =>
    let axes := List.ofFn fun i => unary (w i).val
    have hAxes : (tup axes).length ≤ 9 * n := by
      have h := cvqcPrivate1_tuple_length_le axes 4 (by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        simpa [unary] using Nat.le_of_lt_succ (w i).isLt)
      simpa [axes] using h
    change (tup [[true], tup axes]).length ≤ _
    simp only [cvqcPrivate1_tuple_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil] at *
    omega

private theorem cvqcPrivate1_parityCode_length_le {n : ℕ} (q : ParityLabel n) :
    (parityCode q).length ≤ 38 * n + 26 := by
  have h := cvqcPrivate1_basisCode_length_le q.1
  simp only [parityCode, cvqcPrivate1_tuple_length, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_ofFn]
  omega

private def cvqcPrivate1_smallCodeBound (n : ℕ) : ℕ := 4 * (38 * n + 26) + 11

private theorem cvqcPrivate1_smallCode_length_le {n : ℕ} (q : Small n) :
    (smallCode q).length ≤ cvqcPrivate1_smallCodeBound n := by
  cases q <;>
    simp only [smallCode, cvqcPrivate1_smallCodeBound, cvqcPrivate1_tuple_length, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, List.length_replicate]
  all_goals try omega
  case parity p =>
    have h := cvqcPrivate1_parityCode_length_le p
    omega
  case conjugate a b =>
    have ha := cvqcPrivate1_parityCode_length_le a
    have hb := cvqcPrivate1_parityCode_length_le b
    omega
  case productX r =>
    have h := cvqcPrivate1_parityCode_length_le r
    omega

private def cvqcPrivate1_observableCodeBound (n : ℕ) : ℕ := 4 * cvqcPrivate1_smallCodeBound n + 15

private theorem cvqcPrivate1_observableCode_length_le {n : ℕ} (q : Observable n) :
    (observableCode q).length ≤ cvqcPrivate1_observableCodeBound n := by
  cases q <;>
    simp only [observableCode, cvqcPrivate1_observableCodeBound, cvqcPrivate1_tuple_length, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, List.length_replicate]
  case small q =>
    have h := cvqcPrivate1_smallCode_length_le q
    omega
  case magic a b r c =>
    have ha := cvqcPrivate1_smallCode_length_le a
    have hb := cvqcPrivate1_smallCode_length_le b
    have hr := r.isLt
    have hc := c.isLt
    omega

/-- One framing width for all questions in the public test. An outer
self-delimiting header makes the serialization independent of zero padding. -/
def Question.frameWidth (n : ℕ) : ℕ := 2 * (12 * cvqcPrivate1_observableCodeBound n + 12) + 1

theorem Question.code_fits {n : ℕ} (q : Question n)
    (h : ∀ qs, q = .joint qs → qs.length ≤ 3) :
    2 * q.code.length + 1 ≤ Question.frameWidth n := by
  cases q with
  | basis q =>
    have hq := cvqcPrivate1_basisCode_length_le q
    simp only [Question.code, Question.frameWidth, cvqcPrivate1_observableCodeBound, cvqcPrivate1_smallCodeBound, cvqcPrivate1_tuple_length,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      unary, List.length_replicate]
    omega

  | small q =>
    have hq := cvqcPrivate1_observableCode_length_le q
    simp only [Question.code, Question.frameWidth, cvqcPrivate1_tuple_length, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, List.length_replicate]
    omega
  | joint qs =>
    have hCount := h qs rfl
    have hIn := cvqcPrivate1_tuple_length_le (qs.map observableCode) (cvqcPrivate1_observableCodeBound n) (by
      intro s hs
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
      exact cvqcPrivate1_observableCode_length_le q)
    rw [List.length_map] at hIn
    have hInner := hIn.trans (Nat.mul_le_mul_left _ hCount)
    change 2 * (tup [unary 2, tup (qs.map observableCode)]).length + 1 ≤ _
    rw [cvqcPrivate1_tuple_length]
    simp only [Question.frameWidth, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, unary, List.length_replicate]
    omega
  | bell shifted =>
    simp only [Question.code, Question.frameWidth, cvqcPrivate1_observableCodeBound, cvqcPrivate1_smallCodeBound, cvqcPrivate1_tuple_length,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      unary, List.length_replicate]
    omega

theorem Question.code_fits_of_jointSize {n : ℕ} (q : Question n) (h : q.jointSize ≤ 3) :
    2 * q.code.length + 1 ≤ Question.frameWidth n :=
  q.code_fits (by
    intro qs he
    subst q
    exact h)

/-- A sampled game instance retains its predicate privately. The response
circuits each receive only their own encoded measurement question. -/
structure Trial (n : ℕ) where
  first : Question n
  second : Question n
  check : Str → Str → Bool

def Trial.WithinFrame {n : ℕ} (t : Trial n) : Prop :=
  t.first.jointSize ≤ 3 ∧ t.second.jointSize ≤ 3

def Trial.accepts {n : ℕ} (t : Trial n) (a b : Str) : Bool :=
  decide (a.length = t.first.answerBits ∧ b.length = t.second.answerBits) && t.check a b

/-- The native prover uses fixed output registers. Each public question
specifies the prefix that constitutes its corresponding game answer. -/
def Trial.acceptsReport {n : ℕ} (t : Trial n) (first second : Str) : Bool :=
  t.accepts (first.take t.first.answerBits) (second.take t.second.answerBits)

theorem Trial.acceptsReport_append {n : ℕ} (t : Trial n) (a b pa pb : Str)
    (ha : a.length = t.first.answerBits) (hb : b.length = t.second.answerBits) :
    t.acceptsReport (a ++ pa) (b ++ pb) = t.accepts a b := by
  simp only [Trial.acceptsReport, ← ha, ← hb, List.take_append_of_le_length le_rfl, List.take_length]

theorem reportPrefix_getD (raw : Str) (i width : ℕ) (h : i < width) :
    (raw.take width).getD i false = raw.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

private def cvqcPrivate1_bit (a : Str) (i : ℕ) : Bool := a.getD i false

private def cvqcPrivate1_bits {n : ℕ} (a : Str) : Qubits n := fun i => cvqcPrivate1_bit a i.val

/-- Protocol 1. Sampling a base question pair and taking one marginal produces
the exact consistency wrapper when both choice coins are independently fair. -/
def wrapConsistency {n : ℕ} (t : Trial n) (consistency takeSecond : Bool) : Trial n :=
  if consistency then
    let q := if takeSecond then t.second else t.first
    ⟨q, q, fun a b => a == b⟩
  else t

theorem wrapConsistency_check {n : ℕ} (t : Trial n) (takeSecond : Bool) (a b : Str) :
    (wrapConsistency t true takeSecond).accepts a b =
      (decide (a.length = (if takeSecond then t.second else t.first).answerBits ∧
        b.length = (if takeSecond then t.second else t.first).answerBits) && (a == b)) := rfl

theorem wrapConsistency_withinFrame {n : ℕ} (t : Trial n) (c b : Bool) (h : t.WithinFrame) :
    (wrapConsistency t c b).WithinFrame := by
  cases c
  · exact h
  · cases b
    · exact ⟨h.1, h.1⟩
    · exact ⟨h.2, h.2⟩

/-- Protocol 2. The common pair is asked on the first side, and the second
measurement checks the selected one of its two report bits. -/
def commutation {n : ℕ} (a b : Small n) (takeSecond : Bool) : Trial n :=
  ⟨.joint [.small a, .small b], .small (.small (if takeSecond then b else a)),
    fun u v => cvqcPrivate1_bit u takeSecond.toNat == cvqcPrivate1_bit v 0⟩

theorem commutation_check {n : ℕ} (a b : Small n) (takeSecond : Bool) (u v : Str)
    (h : (commutation a b takeSecond).accepts u v = true) :
    v.getD 0 false = u.getD takeSecond.toNat false := by
  rw [Trial.accepts, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp h.2).symm

theorem commutation_report_check {n : ℕ} (a b : Small n) (takeSecond : Bool) (u raw : Str)
    (h : (commutation a b takeSecond).acceptsReport u raw = true) :
    raw.getD 0 false = u.getD takeSecond.toNat false := by
  have he := commutation_check a b takeSecond (u.take 2) (raw.take 1) h
  rwa [reportPrefix_getD raw 0 1 (by decide), reportPrefix_getD u takeSecond.toNat 2 (by cases takeSecond <;> decide)] at he

def cell {n : ℕ} (a b : Small n) (r c : Fin 3) : Observable n :=
  if r = 0 ∧ c = 1 then .small a else
  if r = 1 ∧ c = 0 then .small b else .magic a b r c

/-- Protocol 3. The seven additional cell labels are specific to the pair of
input observables. Only the last column has odd total parity. -/
def anticommutation {n : ℕ} (a b : Small n) (r c : Fin 3) (useColumn : Bool) : Trial n :=
  let line := List.ofFn fun j : Fin 3 => if useColumn then cell a b j c else cell a b r j
  let inspect := if useColumn then r.val else c.val
  ⟨.joint line, .small (cell a b r c),
    fun u v =>
      (cvqcPrivate1_bit u inspect == cvqcPrivate1_bit v 0) &&
        (xor (xor (cvqcPrivate1_bit u 0) (cvqcPrivate1_bit u 1)) (cvqcPrivate1_bit u 2) == (useColumn && (c == 2)))⟩

/-- Index the same six Magic Square lines by their orientation and line number.
The last coordinate specifies which of that line's three cells Bob receives. -/
def magicLineTrial {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) : Trial n :=
  if column then anticommutation a b slot line true else anticommutation a b line slot false

theorem magicLineTrial_first {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) :
    (magicLineTrial a b column line slot).first = (magicLineTrial a b column line 0).first := by
  cases column <;> rfl

theorem magicLineTrial_second_row_col {n : ℕ} (a b : Small n) (i j : Fin 3) :
    (magicLineTrial a b false i j).second = (magicLineTrial a b true j i).second := rfl

theorem magicLineTrial_first_jointSize {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) :
    (magicLineTrial a b column line slot).first.jointSize = 3 := by
  cases column <;> rfl

theorem magicLineTrial_checks {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) (u v : Str)
    (h : (magicLineTrial a b column line slot).accepts u v = true) :
    v.getD 0 false = u.getD slot.val false ∧
      xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) = (column && (line == 2)) := by
  rw [Trial.accepts, Bool.and_eq_true] at h
  have he : ((u.getD slot.val false == v.getD 0 false) &&
      (xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) == (column && (line == 2)))) = true := by
    cases column <;> exact h.2
  rw [Bool.and_eq_true] at he
  exact ⟨(beq_iff_eq.mp he.1).symm, beq_iff_eq.mp he.2⟩

theorem magicLineTrial_reportChecks {n : ℕ} (a b : Small n) (column : Bool) (line slot : Fin 3) (u raw : Str)
    (h : (magicLineTrial a b column line slot).acceptsReport u raw = true) :
    raw.getD 0 false = u.getD slot.val false ∧
      xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) = (column && (line == 2)) := by
  have hWidth : (magicLineTrial a b column line slot).second.answerBits = 1 := by
    cases column <;> rfl
  have hFirst : (magicLineTrial a b column line slot).first.answerBits = 3 := by
    cases column <;> rfl
  have he := magicLineTrial_checks a b column line slot (u.take 3) (raw.take 1) (by
    simpa only [Trial.acceptsReport, hFirst, hWidth] using h)
  simpa only [reportPrefix_getD raw 0 1 (by decide), reportPrefix_getD u slot.val 3 slot.isLt,
    reportPrefix_getD u 0 3 (by decide), reportPrefix_getD u 1 3 (by decide),
    reportPrefix_getD u 2 3 (by decide)] using he

private def cvqcPrivate1_PAR {n : ℕ} (q : Basis n) (a : Qubits n) : Small n := .parity (q, a)

/-- Protocol 5. Compare the reported bits exactly on the subset of the mixed
basis at which the two questions agree. -/
def mixedBasis {n : ℕ} (w : Axis) (ww : Fin n → Axis) : Trial n :=
  ⟨.basis (.pure w), .basis (.mixed ww),
    fun a b => decide (∀ i : Fin n, ww i = w → cvqcPrivate1_bit a i.val = cvqcPrivate1_bit b i.val)⟩

theorem mixedBasis_check {n : ℕ} (w : Axis) (ww : Fin n → Axis) (a b : Str) :
    (mixedBasis w ww).accepts a b = true ↔
      a.length = n ∧ b.length = n ∧ ∀ i : Fin n, ww i = w → cvqcPrivate1_bit a i.val = cvqcPrivate1_bit b i.val := by
  simp only [mixedBasis, Trial.accepts, Question.answerBits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hBits⟩
    have hLength : a.length = n ∧ b.length = n := of_decide_eq_true h
    exact ⟨hLength.1, hLength.2, hBits⟩
  · rintro ⟨ha, hb, hBits⟩
    exact ⟨decide_eq_true ⟨ha, hb⟩, hBits⟩

/-- Protocol 6. Compare the small answer with the parity of the full report. -/
def smallLarge {n : ℕ} (w : Basis n) (mask : Qubits n) : Trial n :=
  ⟨.small (.small (cvqcPrivate1_PAR w mask)), .basis w, fun a b => cvqcPrivate1_bit a 0 == dotBits (cvqcPrivate1_bits b) mask⟩

/-- Extend a uniformly sampled prefix by its parity, giving the even-weight mask
used by Protocol 8. -/
def evenMask {n : ℕ} (seed : Qubits n) : Qubits (n + 1) :=
  Fin.snoc seed (dotBits seed seed)

/-- Protocol 8. The second question either checks the product relation
including its Hamming-weight sign, or checks a single reported parity. -/
def productRelation {n : ℕ} (z x y : Axis) (mask : Qubits n) (checkSingle takeSecond : Bool) : Trial n :=
  let first := Question.joint [.small (cvqcPrivate1_PAR (.pure z) mask), .small (cvqcPrivate1_PAR (.pure x) mask)]
  if checkSingle then
    ⟨first, .basis (.pure (if takeSecond then x else z)),
      fun a b => cvqcPrivate1_bit a takeSecond.toNat == dotBits (cvqcPrivate1_bits b) mask⟩
  else
    ⟨first, .basis (.pure y), fun a b =>
      xor (dotBits (cvqcPrivate1_bits b) mask) ((hammingWeight mask / 2) % 2 == 1) == xor (cvqcPrivate1_bit a 0) (cvqcPrivate1_bit a 1)⟩

def bellRows (n : ℕ) (shifted : Bool) (i : Fin (bellCount n shifted)) : Fin n × Fin n := by
  have hi := i.isLt
  simp only [bellCount] at hi
  have hb : shifted.toNat ≤ 1 := by cases shifted <;> decide
  exact (⟨shifted.toNat + 2 * i.val, by omega⟩, ⟨shifted.toNat + 2 * i.val + 1, by omega⟩)

private def cvqcPrivate1_pairReport {n : ℕ} (shifted component : Bool) (i : Fin (bellCount n shifted)) (a : Str) : Bool :=
  cvqcPrivate1_bit a (component.toNat * bellCount n shifted + i.val)

private def cvqcPrivate1_pairParity {n : ℕ} (shifted : Bool) (i : Fin (bellCount n shifted)) (b : Str) : Bool :=
  let p := bellRows n shifted i
  xor (cvqcPrivate1_bit b p.1.val) (cvqcPrivate1_bit b p.2.val)

/-- Protocol 11 Item 2, with both brick-wall matchings in the original row order. -/
def bellBasis (n : ℕ) (shifted component : Bool) : Trial n :=
  ⟨.bell shifted, .basis (.pure (if component then Z else X)), fun a b =>
    decide (∀ i : Fin (bellCount n shifted), cvqcPrivate1_pairParity shifted i b = cvqcPrivate1_pairReport shifted component i a)⟩

def alternatingGF (n : ℕ) (i : Fin n) : Axis := if i.val % 2 = 0 then G else F

/-- Protocol 11 Item 3, including the conditional parity rejection. -/
def signConsistency (n : ℕ) (shifted mixed : Bool) : Trial n :=
  ⟨.bell shifted, .basis (if mixed then .mixed (alternatingGF n) else .pure G), fun a b =>
    decide (∀ i : Fin (bellCount n shifted), cvqcPrivate1_pairReport shifted true i a ≠ mixed →
      cvqcPrivate1_pairParity shifted i b ≠ xor (cvqcPrivate1_pairReport shifted false i a) (cvqcPrivate1_pairReport shifted true i a))⟩

/-- Protocol 11 Item 5. The unique imperfect-completeness item receives
the original questions without the consistency wrapper. -/
def chsh (n : ℕ) (x y : Bool) : Trial n :=
  ⟨.basis (.pure (if x then X else Y)), .basis (.pure (if y then G else F)), fun a b =>
    xor (cvqcPrivate1_bit a 0) (cvqcPrivate1_bit b 0) == (x && !y)⟩

def preparationQuestion (n : ℕ) (w : Fin n → Axis) : Question n := .basis (.mixed w)

theorem preparationQuestion_answerBits (n : ℕ) (w : Fin n → Axis) :
    (preparationQuestion n w).answerBits = n := rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceBank


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate ComplexOrder

/-- The nine-qubit source basis of Section 12, parameterized by the number of extracted
qubits so that each tag or computation register uses the same one-site projector. -/
noncomputable def sourceBankState {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y => ∏ i, sourceTagState (W i, v i) (x i) (y i)

theorem sourceBankState_mul {n : ℕ} (W : Fin n → Fin 5) (v w : Qubits n) :
    sourceBankState W v * sourceBankState W w = if v = w then sourceBankState W v else 0 := by
  classical
  have hEntry (x y : Qubits n) :
      (sourceBankState W v * sourceBankState W w) x y =
        ∏ i, (sourceTagState (W i, v i) * sourceTagState (W i, w i)) (x i) (y i) := by
    simp only [Matrix.mul_apply, sourceBankState, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]
  ext x y
  rw [hEntry]
  simp only [sourceTagState_mul]
  by_cases h : v = w
  · subst w
    simp [sourceBankState]
  · simp only [if_neg h, Matrix.zero_apply]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem sourceBankState_sum {n : ℕ} (W : Fin n → Fin 5) :
    (∑ v : Qubits n, sourceBankState W v) = 1 := by
  classical
  ext x y
  simp only [Matrix.sum_apply, sourceBankState, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i (a : Bool) => sourceTagState (W i, a) (x i) (y i))]
  have hOne (i : Fin n) : (∑ a : Bool, sourceTagState (W i, a) (x i) (y i)) =
      (1 : Matrix Bool Bool ℂ) (x i) (y i) := by
    simpa only [Matrix.sum_apply] using congrFun (congrFun (sourceTagState_sum (W i)) (x i)) (y i)
  simp_rw [hOne]
  by_cases h : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem sourceBankState_hermitian {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    (sourceBankState W v)ᴴ = sourceBankState W v := by
  ext x y
  simp only [Matrix.conjTranspose_apply, sourceBankState, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (congrFun (sourceTagState_hermitian (W i) (v i)) (x i)) (y i)

theorem sourceBankState_trace {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    (sourceBankState W v).trace = 1 := by
  classical
  change (∑ x : Qubits n, ∏ i, sourceTagState (W i, v i) (x i) (x i)) = _
  rw [← Fintype.prod_sum (fun i (b : Bool) => sourceTagState (W i, v i) b b)]
  have hOne (i : Fin n) : (∑ b : Bool, sourceTagState (W i, v i) b b) = 1 :=
    sourceTagState_trace (W i) (v i)
  simp only [hOne, Finset.prod_const_one]

theorem sourceBankState_conj {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    (sourceBankState W v).map star =
      sourceBankState (fun i => (sourceTagConjugation (W i, v i)).1)
        (fun i => (sourceTagConjugation (W i, v i)).2) := by
  ext x y
  simp only [Matrix.map_apply, sourceBankState, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (congrFun (sourceTagState_conj (W i, v i)) (x i)) (y i)

/-- The flag-controlled projection explicitly includes complex conjugation of the bank and
leaves the residual prover memory untouched. -/
noncomputable def sourceExtractionProjector {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n)
    (M : Type*) [DecidableEq M] : Matrix (Qubits n × (Bool × M)) (Qubits n × (Bool × M)) ℂ :=
  sourceBankState W v ⊗ₖ flagProjector M false +
    (sourceBankState W v).map star ⊗ₖ flagProjector M true

/-- The test's flag-dependent measurement has a positive preparation projector. -/
theorem sourceBankState_posSemidef {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n) :
    (sourceBankState W v).PosSemidef := by
  classical
  have h := Matrix.posSemidef_conjTranspose_mul_self (sourceBankState W v)
  simpa only [sourceBankState_hermitian, sourceBankState_mul, if_true] using h

theorem sourceExtractionProjector_hermitian {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n)
    (M : Type*) [DecidableEq M] : (sourceExtractionProjector W v M)ᴴ = sourceExtractionProjector W v M := by
  simp only [sourceExtractionProjector, sourceBankState_conj, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, sourceBankState_hermitian, flagProjector_conjTranspose]

theorem sourceExtractionProjector_idempotent {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n)
    (M : Type*) [Fintype M] [DecidableEq M] :
    sourceExtractionProjector W v M * sourceExtractionProjector W v M = sourceExtractionProjector W v M := by
  simp only [sourceExtractionProjector, sourceBankState_conj, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, sourceBankState_mul, if_true, flagProjector_mul, Bool.false_eq_true,
    Bool.true_eq_false, if_false, Matrix.kronecker_zero, zero_add, add_zero]

/-- The virtual check's failure probability on an extracted pure branch is exactly
its squared projected amplitude. Squaring introduces no additional loss. -/
theorem sourceExtraction_failure_eq_projectedBornWeight {n : ℕ} (W : Fin n → Fin 5) (v : Qubits n)
    (M : Type*) [Fintype M] [DecidableEq M] (ψ : Qubits n × (Bool × M) → ℂ) :
    let P := sourceExtractionProjector W v M
    (((1 - P) * Matrix.vecMulVec ψ (star ψ)).trace).re = ∑ x, ‖((1 - P) *ᵥ ψ) x‖ ^ 2 := by
  let P := sourceExtractionProjector W v M
  have hPP : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, P, sourceExtractionProjector_hermitian,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, sourceExtractionProjector_idempotent]
    abel
  change (((1 - P) * Matrix.vecMulVec ψ (star ψ)).trace).re = _
  rw [← refMass_ket, refMass, Matrix.trace_mul_cycle, hPP]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNTestSampler


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private def cvqcPrivate3_parity {n : ℕ} (w : Axis) (m : Qubits n) : Small n := .parity (.pure w, m)

private def cvqcPrivate3_answer (a : Str) (i : ℕ) : Bool := a.getD i false

/-- Independent randomness for the named commutation leaves. -/
structure CommutationCoins where
  takeSecond : Bool
  row : Fin 3
  column : Fin 3
  useColumn : Bool
  consistent : Bool
  secondMarginal : Bool
  deriving DecidableEq, Fintype

private def CommutationCoins.cvqcPrivate3_wrap {n : ℕ} (c : CommutationCoins) (t : Trial n) : Trial n :=
  wrapConsistency t c.consistent c.secondMarginal

private def CommutationCoins.cvqcPrivate3_comm {n : ℕ} (c : CommutationCoins) (a b : Small n) : Trial n :=
  c.cvqcPrivate3_wrap (commutation a b c.takeSecond)

private def CommutationCoins.cvqcPrivate3_anti {n : ℕ} (c : CommutationCoins) (a b : Small n) : Trial n :=
  c.cvqcPrivate3_wrap (anticommutation a b c.row c.column c.useColumn)

/-- Independent randomness for all of Protocol 4. Unused coordinates of the
randomness do not alter its question distribution. -/
structure ConjugationCoins where
  part : Fin 3
  relation : Fin 5
  commutation : CommutationCoins
  conjugateQuestion : Fin 4
  takeB : Bool
  productQuestion : Fin 3
  consistent : Bool
  secondMarginal : Bool
  deriving DecidableEq

abbrev ConjugationShape :=
  (Fin 3 × Fin 5 × CommutationCoins × Fin 4) × (Bool × Fin 3 × Bool × Bool)

def conjugationProduct : ConjugationCoins ≃ ConjugationShape where
  toFun c := ((c.part, c.relation, c.commutation, c.conjugateQuestion),
    (c.takeB, c.productQuestion, c.consistent, c.secondMarginal))
  invFun
    | ((i, r, c, q), (b, p, s, m)) => ⟨i, r, c, q, b, p, s, m⟩
  left_inv := by rintro ⟨i, r, c, q, b, p, s, m⟩; rfl
  right_inv := by rintro ⟨⟨i, r, c, q⟩, ⟨b, p, s, m⟩⟩; rfl

instance : Fintype ConjugationCoins := Fintype.ofEquiv ConjugationShape conjugationProduct.symm

def conjugateCharacterization {n : ℕ} (a b : ParityLabel n)
    (alice : Fin 4) (takeB : Bool) : Trial n :=
  let questions : Fin 4 → Small n := ![.parity a, .parity b, .conjugate a b, .auxiliaryZ]
  let first := Question.small (.small (questions alice))
  let second := Question.joint [.small (.parity (if takeB then b else a)), .small .auxiliaryZ]
  let check (u v : Str) : Bool :=
    let compared := cvqcPrivate3_answer u 0 == cvqcPrivate3_answer v 0
    if alice = 0 then takeB || compared
    else if alice = 1 then !takeB || compared
    else if alice = 2 then (takeB != cvqcPrivate3_answer v 1) || compared
    else cvqcPrivate3_answer u 0 == cvqcPrivate3_answer v 1
  ⟨first, second, check⟩

def productXCharacterization {n : ℕ} (r : ParityLabel n) (alice : Fin 3) : Trial n :=
  let questions : Fin 3 → Small n := ![.parity r, .auxiliaryX, .productX r]
  ⟨.small (.small (questions alice)), .joint [.small (.parity r), .small .auxiliaryX],
    fun u v => cvqcPrivate3_answer u 0 ==
      if alice = 0 then cvqcPrivate3_answer v 0 else if alice = 1 then cvqcPrivate3_answer v 1 else xor (cvqcPrivate3_answer v 0) (cvqcPrivate3_answer v 1)⟩

/-- Protocol 4, with its own consistency wrapper and the wrapped named
commutation and anticommutation subtests. -/
def conjugation {n : ℕ} (a b r : ParityLabel n) (c : ConjugationCoins) : Trial n :=
  let t := if c.part = 0 then
      let k := c.relation
      if k = 0 then c.commutation.cvqcPrivate3_comm (.productX r) (.conjugate a b)
      else if k = 1 then c.commutation.cvqcPrivate3_anti .auxiliaryX .auxiliaryZ
      else if k = 2 then c.commutation.cvqcPrivate3_comm (.parity a) .auxiliaryX
      else if k = 3 then c.commutation.cvqcPrivate3_comm (.parity b) .auxiliaryX
      else c.commutation.cvqcPrivate3_comm (.parity r) .auxiliaryZ
    else if c.part = 1 then conjugateCharacterization a b c.conjugateQuestion c.takeB
    else productXCharacterization r c.productQuestion
  wrapConsistency t c.consistent c.secondMarginal

private def cvqcPrivate3_distinctIndex (i : Fin 3) (j : Fin 2) : Fin 3 :=
  if j.val < i.val then ⟨j.val, by have := j.isLt; omega⟩
  else ⟨j.val + 1, by have := j.isLt; omega⟩

theorem distinctIndex_ne (i : Fin 3) (j : Fin 2) : cvqcPrivate3_distinctIndex i j ≠ i := by
  intro h
  have hEq := congrArg Fin.val h
  unfold cvqcPrivate3_distinctIndex at hEq
  split at hEq <;> simp only at hEq <;> omega

private theorem cvqcPrivate3_distinctIndex_onto (i j : Fin 3) (h : j ≠ i) : ∃ p, cvqcPrivate3_distinctIndex i p = j := by
  decide +revert

/-- All random choices required by Protocol 11 and its named subtests.
Uniform independent coordinates give the ideal test distribution. -/
structure CliffordCoins (n : ℕ) where
  item : Fin 6
  groupItem : Fin 5
  conjugationItem : Fin 3
  conjugationRelation : Fin 3
  ax₁ : Fin 3
  ax₂ : Fin 2
  pureAxis : Fin 5
  relationBit : Bool
  selectBit : Bool
  pairing : Bool
  component : Bool
  consistent : Bool
  secondMarginal : Bool
  mask : Qubits (n + 1)
  otherMask : Qubits (n + 1)
  evenSeed : Qubits n
  mixed : Fin (n + 1) → Axis
  mixedXY : Qubits (n + 1)
  commutation : CommutationCoins
  conjugation : ConjugationCoins
  deriving DecidableEq

abbrev CliffordShape (n : ℕ) :=
  (Fin 6 × Fin 5 × Fin 3 × Fin 3 × Fin 3 × Fin 2 × Fin 5) ×
  (Bool × Bool × Bool × Bool × Bool × Bool) ×
  (Qubits (n + 1) × Qubits (n + 1) × Qubits n × (Fin (n + 1) → Axis) × Qubits (n + 1)) ×
  (CommutationCoins × ConjugationCoins)

def cliffordProduct (n : ℕ) : CliffordCoins n ≃ CliffordShape n where
  toFun c := ((c.item, c.groupItem, c.conjugationItem, c.conjugationRelation, c.ax₁, c.ax₂, c.pureAxis),
    (c.relationBit, c.selectBit, c.pairing, c.component, c.consistent, c.secondMarginal),
    (c.mask, c.otherMask, c.evenSeed, c.mixed, c.mixedXY), (c.commutation, c.conjugation))
  invFun
    | ((i, g, j, r, a, b, p), (d, s, x, y, v, w), (f, h, u, m, t), (cc, cj)) =>
      ⟨i, g, j, r, a, b, p, d, s, x, y, v, w, f, h, u, m, t, cc, cj⟩
  left_inv := by rintro ⟨i, g, j, r, a, b, p, d, s, x, y, v, w, f, h, u, m, t, cc, cj⟩; rfl
  right_inv := by
    rintro ⟨⟨i, g, j, r, a, b, p⟩, ⟨d, s, x, y, v, w⟩, ⟨f, h, u, m, t⟩, ⟨cc, cj⟩⟩
    rfl

instance (n : ℕ) : Fintype (CliffordCoins n) := Fintype.ofEquiv (CliffordShape n) (cliffordProduct n).symm

private def CliffordCoins.cvqcPrivate3_wrap {n : ℕ} (c : CliffordCoins n) (t : Trial (n + 1)) : Trial (n + 1) :=
  wrapConsistency t c.consistent c.secondMarginal

/-- Protocol 7 draws two distinct basis labels for the (anti)commutation part. -/
def commutationRelation {n : ℕ} (axes : Fin 3 → Axis) (c : CliffordCoins n) : Trial (n + 1) :=
  let a := axes c.ax₁
  let b := axes (cvqcPrivate3_distinctIndex c.ax₁ c.ax₂)
  if c.relationBit then
    if dotBits c.mask c.otherMask then c.commutation.cvqcPrivate3_anti (cvqcPrivate3_parity a c.mask) (cvqcPrivate3_parity b c.otherMask)
    else c.commutation.cvqcPrivate3_comm (cvqcPrivate3_parity a c.mask) (cvqcPrivate3_parity b c.otherMask)
  else c.cvqcPrivate3_wrap (smallLarge (.pure a) c.mask)

def mixedFromBits {n : ℕ} (x y : Axis) (word : Qubits n) : Fin n → Axis :=
  fun i => if word i then y else x

/-- Protocol 9 is a dispatcher. The selected named leaf is consistency wrapped. -/
def cliffordConjugation {n : ℕ} (c : CliffordCoins n) : Trial (n + 1) :=
  let A := Basis.mixed (mixedFromBits X Y c.mask)
  if c.conjugationItem = 0 then
    if c.conjugationRelation = 0 then
      conjugation (.pure G, c.mask) (.pure F, c.mask) (.pure Y, c.mask) c.conjugation
    else if c.conjugationRelation = 1 then
      conjugation (.pure X, c.mask) (.pure Y, c.mask) (.pure G, c.mask) c.conjugation
    else conjugation (.pure X, c.otherMask) (A, c.otherMask) (.pure G, c.mask) c.conjugation
  else if c.conjugationItem = 1 then
    let axes : Fin 5 → Basis (n + 1) := ![A, .pure X, .pure Y, .pure G, .pure F]
    c.cvqcPrivate3_wrap (smallLarge (axes c.pureAxis) c.otherMask)
  else
    c.cvqcPrivate3_wrap (mixedBasis (if c.selectBit then Y else X) (mixedFromBits X Y c.mixedXY))

/-- Protocol 10 dispatches to exactly the five named group relations. -/
def cliffordGroup {n : ℕ} (c : CliffordCoins n) : Trial (n + 1) :=
  if c.groupItem = 0 then commutationRelation ![X, Y, Z] c
  else if c.groupItem = 1 then commutationRelation ![Z, F, G] c
  else if c.groupItem = 2 then c.cvqcPrivate3_wrap (productRelation X Z Y (evenMask c.evenSeed) c.relationBit c.selectBit)
  else if c.groupItem = 3 then c.cvqcPrivate3_wrap (productRelation G Z F (evenMask c.evenSeed) c.relationBit c.selectBit)
  else cliffordConjugation c

/-- Protocol 11. The Bell, sign and CHSH items are the unwrapped inline tests. -/
def cliffordTrial {n : ℕ} (c : CliffordCoins n) : Trial (n + 1) :=
  if c.item = 0 then cliffordGroup c
  else if c.item = 1 then bellBasis (n + 1) c.pairing c.component
  else if c.item = 2 then signConsistency (n + 1) c.pairing c.component
  else if c.item = 3 then
    c.cvqcPrivate3_wrap (mixedBasis (if c.selectBit then F else G) (alternatingGF (n + 1)))
  else if c.item = 4 then chsh (n + 1) c.pairing c.component
  else c.cvqcPrivate3_wrap (mixedBasis c.pureAxis c.mixed)

abbrev SourceTestCoins := CliffordCoins 8

def sourceTrial (c : SourceTestCoins) : Trial 9 := cliffordTrial c

def sourceAxes (group : Bool) : Fin 3 → Axis :=
  if group then ![Z, F, G] else ![X, Y, Z]

/-- Every ordered pair of distinct bases and both parity masks occur with
the literal selected (anti)commutation leaf and its consistency branches. -/
theorem sourceTrial_relation (c₀ : SourceTestCoins) (group : Bool) (i j : Fin 3) (h : j ≠ i)
    (a b : Qubits 9) (cc : CommutationCoins) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c =
        let A := Small.parity (.pure (sourceAxes group i), a)
        let B := Small.parity (.pure (sourceAxes group j), b)
        wrapConsistency (if dotBits a b then anticommutation A B cc.row cc.column cc.useColumn
          else commutation A B cc.takeSecond) cc.consistent cc.secondMarginal := by
  obtain ⟨p, hp⟩ := cvqcPrivate3_distinctIndex_onto i j h
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := if group then 1 else 0
    relationBit := true
    ax₁ := i
    ax₂ := p
    mask := a
    otherMask := b
    commutation := cc }
  refine ⟨c, rfl, ?_⟩
  cases group <;> cases hDot : dotBits a b <;>
    simp [c, sourceTrial, cliffordTrial, cliffordGroup, commutationRelation, sourceAxes, hp, hDot,
      CommutationCoins.cvqcPrivate3_anti, CommutationCoins.cvqcPrivate3_comm, CommutationCoins.cvqcPrivate3_wrap, cvqcPrivate3_parity]

/-- The small/large consistency comparison for every pure mask and axis in
either of the two source triples has positive sampler probability. -/
theorem sourceTrial_smallLarge (c₀ : SourceTestCoins) (group : Bool) (i : Fin 3) (a : Qubits 9)
    (consistent secondMarginal : Bool) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c = wrapConsistency (smallLarge (.pure (sourceAxes group i)) a) consistent secondMarginal := by
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := if group then 1 else 0
    relationBit := false
    ax₁ := i
    mask := a
    consistent := consistent
    secondMarginal := secondMarginal }
  refine ⟨c, rfl, ?_⟩
  cases group <;>
    simp [c, sourceTrial, cliffordTrial, cliffordGroup, commutationRelation, CliffordCoins.cvqcPrivate3_wrap, sourceAxes]

/-- All three even-product checks occur for each seed of either product family. -/
theorem sourceTrial_evenProduct (c₀ : SourceTestCoins) (group : Bool) (a : Qubits 8)
    (checkSingle takeSecond consistent secondMarginal : Bool) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c = wrapConsistency
        (productRelation (if group then G else X) Z (if group then F else Y) (evenMask a) checkSingle takeSecond)
        consistent secondMarginal := by
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := if group then 3 else 2
    evenSeed := a
    relationBit := checkSingle
    selectBit := takeSecond
    consistent := consistent
    secondMarginal := secondMarginal }
  refine ⟨c, rfl, ?_⟩
  cases group <;> simp [c, sourceTrial, cliffordTrial, cliffordGroup, CliffordCoins.cvqcPrivate3_wrap]

def sourceConjugationLabels (relation : Fin 3) (a b : Qubits 9) :
    ParityLabel 9 × ParityLabel 9 × ParityLabel 9 :=
  if relation = 0 then ((.pure G, a), (.pure F, a), (.pure Y, a))
  else if relation = 1 then ((.pure X, a), (.pure Y, a), (.pure G, a))
  else ((.pure X, b), (.mixed (mixedFromBits X Y a), b), (.pure G, a))

/-- Arbitrary finite choices in the three literal conjugation instances
occur in the actual source sampler. -/
theorem sourceTrial_conjugationLeaf (c₀ : SourceTestCoins) (relation : Fin 3)
    (a b : Qubits 9) (choice : ConjugationCoins) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c =
        let p := sourceConjugationLabels relation a b
        conjugation p.1 p.2.1 p.2.2 choice := by
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := 4
    conjugationItem := 0
    conjugationRelation := relation
    mask := a
    otherMask := b
    conjugation := choice }
  refine ⟨c, rfl, ?_⟩
  by_cases h₀ : relation = 0
  · simp [c, h₀, sourceTrial, cliffordTrial, cliffordGroup, cliffordConjugation, sourceConjugationLabels]
  · by_cases h₁ : relation = 1
    · simp [c, h₀, h₁, sourceTrial, cliffordTrial, cliffordGroup, cliffordConjugation, sourceConjugationLabels]
    · simp [c, h₀, h₁, sourceTrial, cliffordTrial, cliffordGroup, cliffordConjugation, sourceConjugationLabels]

theorem sourceTrial_conjugation_smallLarge_mixed (c₀ : SourceTestCoins) (a b : Qubits 9) (mode : Bool) :
    ∃ c : SourceTestCoins, c.item = 0 ∧
      sourceTrial c = wrapConsistency (smallLarge (.mixed (mixedFromBits X Y a)) b) mode false := by
  let c : SourceTestCoins := { c₀ with
    item := 0
    groupItem := 4
    conjugationItem := 1
    pureAxis := 0
    mask := a
    otherMask := b
    consistent := mode
    secondMarginal := false }
  exact ⟨c, rfl, rfl⟩

/-- The preparation question for every requested bank occurs in the first
question set via the Bob-marginal branch of the final mixed-basis test. -/
theorem sourceTrial_preparation_question (c : SourceTestCoins) (w : Fin 9 → Axis) :
    (sourceTrial { c with item := 5, consistent := true, secondMarginal := true, mixed := w }).first =
      preparationQuestion 9 w := by
  simp [sourceTrial, cliffordTrial, CliffordCoins.cvqcPrivate3_wrap, wrapConsistency, mixedBasis, preparationQuestion]

private theorem cvqcPrivate3_comm_withinFrame {n : ℕ} (c : CommutationCoins) (a b : Small n) :
    (c.cvqcPrivate3_comm a b).WithinFrame :=
  wrapConsistency_withinFrame _ _ _ (by simp [commutation, Trial.WithinFrame, Question.jointSize])

private theorem cvqcPrivate3_anti_withinFrame {n : ℕ} (c : CommutationCoins) (a b : Small n) :
    (c.cvqcPrivate3_anti a b).WithinFrame :=
  wrapConsistency_withinFrame _ _ _ (by simp [anticommutation, Trial.WithinFrame, Question.jointSize])

private theorem cvqcPrivate3_conjugation_withinFrame {n : ℕ} (a b r : ParityLabel n) (c : ConjugationCoins) :
    (conjugation a b r c).WithinFrame := by
  apply wrapConsistency_withinFrame
  dsimp only
  split_ifs <;> first
    | exact cvqcPrivate3_comm_withinFrame _ _ _
    | exact cvqcPrivate3_anti_withinFrame _ _ _
    | simp [conjugateCharacterization, productXCharacterization, Trial.WithinFrame, Question.jointSize]

private theorem cvqcPrivate3_mixedBasis_withinFrame {n : ℕ} (w : Axis) (ww : Fin n → Axis) :
    (mixedBasis w ww).WithinFrame := by simp [mixedBasis, Trial.WithinFrame, Question.jointSize]

private theorem cvqcPrivate3_smallLarge_withinFrame {n : ℕ} (w : Basis n) (m : Qubits n) :
    (smallLarge w m).WithinFrame := by simp [smallLarge, Trial.WithinFrame, Question.jointSize]

private theorem cvqcPrivate3_productRelation_withinFrame {n : ℕ} (z x y : Axis) (m : Qubits n) (c b : Bool) :
    (productRelation z x y m c b).WithinFrame := by
  cases c <;> simp [productRelation, Trial.WithinFrame, Question.jointSize]

private theorem cvqcPrivate3_commutationRelation_withinFrame {n : ℕ} (axes : Fin 3 → Axis) (c : CliffordCoins n) :
    (commutationRelation axes c).WithinFrame := by
  unfold commutationRelation
  split_ifs
  · exact cvqcPrivate3_anti_withinFrame _ _ _
  · exact cvqcPrivate3_comm_withinFrame _ _ _
  · exact wrapConsistency_withinFrame _ _ _ (cvqcPrivate3_smallLarge_withinFrame _ _)

private theorem cvqcPrivate3_cliffordConjugation_withinFrame {n : ℕ} (c : CliffordCoins n) :
    (cliffordConjugation c).WithinFrame := by
  unfold cliffordConjugation
  split_ifs <;> first
    | exact cvqcPrivate3_conjugation_withinFrame _ _ _ _
    | exact wrapConsistency_withinFrame _ _ _ (cvqcPrivate3_smallLarge_withinFrame _ _)
    | exact wrapConsistency_withinFrame _ _ _ (cvqcPrivate3_mixedBasis_withinFrame _ _)

private theorem cvqcPrivate3_cliffordGroup_withinFrame {n : ℕ} (c : CliffordCoins n) :
    (cliffordGroup c).WithinFrame := by
  unfold cliffordGroup
  split_ifs
  · exact cvqcPrivate3_commutationRelation_withinFrame _ _
  · exact cvqcPrivate3_commutationRelation_withinFrame _ _
  · exact wrapConsistency_withinFrame _ _ _ (cvqcPrivate3_productRelation_withinFrame _ _ _ _ _ _)
  · exact wrapConsistency_withinFrame _ _ _ (cvqcPrivate3_productRelation_withinFrame _ _ _ _ _ _)
  · exact cvqcPrivate3_cliffordConjugation_withinFrame _

/-- One shared frame contains every first and second question of the test,
including all named wrappers. -/
theorem cliffordTrial_withinFrame {n : ℕ} (c : CliffordCoins n) :
    (cliffordTrial c).WithinFrame := by
  unfold cliffordTrial
  split_ifs <;> first
    | exact cvqcPrivate3_cliffordGroup_withinFrame _
    | exact wrapConsistency_withinFrame _ _ _ (cvqcPrivate3_mixedBasis_withinFrame _ _)
    | simp [bellBasis, signConsistency, chsh, Trial.WithinFrame, Question.jointSize]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceGateRecords


set_option autoImplicit false

namespace QSampVerif.SourceGateRecords

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

/-- A normalized source record consists of its opcode and two unary operands.
The second operand is zero for a single-wire instruction. -/
def record (op i j : ℕ) : Str := tup [unary op, unary i, unary j]

/-- Normalize the source instruction fields before compiling each gate. -/
def gateRecord {n : ℕ} : Instr n → Str
  | .h i => record 0 i.val 0
  | .s i => record 1 i.val 0
  | .t i => record 2 i.val 0
  | .x i => record 3 i.val 0
  | .cnot i j _ => record 4 i.val j.val

private inductive cvqcPrivate4_Stack where
  | input | reversed | output
  deriving DecidableEq

private instance cvqcPrivate4_instFintypeStack : Fintype cvqcPrivate4_Stack where
  elems := {.input, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate4_Label where
  | tag (code : Fin 5) | first (hasSecond : Bool) | second | finish
  deriving DecidableEq, Fintype

private def cvqcPrivate4_writeReverse (bytes : Str) : List (cvqcPrivate4_Stack × Bool) := bytes.map fun b => (.reversed, b)

private def cvqcPrivate4_firstSuffix (hasSecond : Bool) : Str := if hasSecond then [true, false] else [true, false, true, false, false]

private def cvqcPrivate4_fieldBytes (i : ℕ) : Str := unary (4 * i) ++ [true, false]

private def cvqcPrivate4_tagDone (tag : Fin 5) : Stmt cvqcPrivate4_Stack cvqcPrivate4_Label :=
  write (cvqcPrivate4_writeReverse (cvqcPrivate4_fieldBytes tag.val)) (jump (.first (decide (tag = 4))))

private def cvqcPrivate4_fieldWrites : List (cvqcPrivate4_Stack × Bool) := List.replicate 4 (.reversed, true)

private def cvqcPrivate4_afterFirst (hasSecond : Bool) : cvqcPrivate4_Label := if hasSecond then .second else .tag 0

private def cvqcPrivate4_program : cvqcPrivate4_Label → Stmt cvqcPrivate4_Stack cvqcPrivate4_Label
  | .tag op => countUnary .input cvqcPrivate4_Label.tag (fun t => t + 1) cvqcPrivate4_tagDone (fun _ => jump .finish) op
  | .first hasSecond => scanUnary .input cvqcPrivate4_fieldWrites (.first hasSecond)
      (write (cvqcPrivate4_writeReverse (cvqcPrivate4_firstSuffix hasSecond)) (jump (cvqcPrivate4_afterFirst hasSecond)))
  | .second => scanUnary .input cvqcPrivate4_fieldWrites .second (write (cvqcPrivate4_writeReverse [true, false, false]) (jump (.tag 0)))
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate4_Config := Cfg cvqcPrivate4_Stack cvqcPrivate4_Label
private abbrev cvqcPrivate4_Run (a b : cvqcPrivate4_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate4_program) a (some b) t

private def cvqcPrivate4_store (input rev out : Str) : Stacks cvqcPrivate4_Stack
  | .input => input
  | .reversed => rev
  | .output => out

private def cvqcPrivate4_live (l : cvqcPrivate4_Label) (input rev : Str) : cvqcPrivate4_Config := cfg l (cvqcPrivate4_store input rev [])

private def cvqcPrivate4_final (out : Str) : cvqcPrivate4_Config := ⟨none, none, cvqcPrivate4_store [] [] out⟩

private theorem cvqcPrivate4_update_input (input rest rev : Str) :
    Function.update (cvqcPrivate4_store input rev []) .input rest = cvqcPrivate4_store rest rev [] := by
  funext k
  cases k <;> rfl

private theorem cvqcPrivate4_write_store (bytes input rev : Str) :
    deposit (cvqcPrivate4_writeReverse bytes) (cvqcPrivate4_store input rev []) = cvqcPrivate4_store input (bytes.reverse ++ rev) [] := by
  funext k
  rw [deposit_apply]
  cases k <;> simp [cvqcPrivate4_writeReverse, cvqcPrivate4_store, List.filterMap_map]

private theorem cvqcPrivate4_flatten_unary_multiple (k n : ℕ) : (List.replicate n (unary k)).flatten = unary (k * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm]
    exact (List.replicate_add k (k * n) true).symm

private theorem cvqcPrivate4_frame_unary (n : ℕ) : (unary n).flatMap (fun b => [true, b]) = unary (2 * n) := by
  simpa [unary, List.flatMap_replicate, Nat.mul_comm] using cvqcPrivate4_flatten_unary_multiple 2 n

private theorem cvqcPrivate4_frame_record (op i j : ℕ) : selfDelim (record op i j) =
    cvqcPrivate4_fieldBytes op ++ (cvqcPrivate4_fieldBytes i ++ (cvqcPrivate4_fieldBytes j ++ [false])) := by
  simp only [selfDelim, record, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_append, cvqcPrivate4_frame_unary, cvqcPrivate4_fieldBytes, List.append_assoc]
  rw [show 2 * (2 * op) = 4 * op by omega, show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * j) = 4 * j by omega]

private def cvqcPrivate4_tagRun (tag : Fin 5) (input rev : Str) :
    cvqcPrivate4_Run (cvqcPrivate4_live (.tag 0) (encNat tag.val ++ input) rev)
      (cvqcPrivate4_live (.first (decide (tag = 4))) input ((cvqcPrivate4_fieldBytes tag.val).reverse ++ rev)) (tag.val + 1) := by
  let S := cvqcPrivate4_store (encNat tag.val ++ input) rev []
  have h := countUnaryExecution cvqcPrivate4_program cvqcPrivate4_Stack.input cvqcPrivate4_Label.tag (fun x => x + 1) cvqcPrivate4_tagDone (fun _ => jump .finish)
    (fun _ => rfl) 0 S tag.val input (by simp [S, cvqcPrivate4_store, encNat])
  have hTag : ((fun x : Fin 5 => x + 1)^[tag.val]) 0 = tag := by fin_cases tag <;> decide
  rwa [hTag, cvqcPrivate4_update_input, cvqcPrivate4_tagDone, stepAux_write, stepAux_jump, cvqcPrivate4_write_store] at h

private def cvqcPrivate4_fieldRun (label next : cvqcPrivate4_Label) (suffix : Str) (j : ℕ) (input rev : Str)
    (hProg : cvqcPrivate4_program label = scanUnary .input cvqcPrivate4_fieldWrites label (write (cvqcPrivate4_writeReverse suffix) (jump next))) :
    cvqcPrivate4_Run (cvqcPrivate4_live label (encNat j ++ input) rev)
      (cvqcPrivate4_live next input ((unary (4 * j) ++ suffix).reverse ++ rev)) (j + 1) := by
  let S := cvqcPrivate4_store (encNat j ++ input) rev []
  have h := scanUnaryExecution cvqcPrivate4_program cvqcPrivate4_Stack.input cvqcPrivate4_fieldWrites label (write (cvqcPrivate4_writeReverse suffix) (jump next))
    hProg (by decide) S j input (by simp [S, cvqcPrivate4_store, encNat])
  have hStore : deposit (List.replicate j cvqcPrivate4_fieldWrites).flatten (Function.update S .input input) =
      cvqcPrivate4_store input (unary (4 * j) ++ rev) [] := by
    rw [cvqcPrivate4_update_input]
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [cvqcPrivate4_store, cvqcPrivate4_fieldWrites]
    exact cvqcPrivate4_flatten_unary_multiple 4 j
  rw [hStore, stepAux_write, stepAux_jump, cvqcPrivate4_write_store] at h
  simpa [cvqcPrivate4_live, S, List.reverse_append, List.append_assoc, unary] using h

private def cvqcPrivate4_oneGateRun (op : Fin 5) (hOp : op ≠ 4) (i : ℕ) (input rev : Str) :
    cvqcPrivate4_Run (cvqcPrivate4_live (.tag 0) ((encNat op.val ++ encNat i) ++ input) rev)
      (cvqcPrivate4_live (.tag 0) input ((selfDelim (record op.val i 0)).reverse ++ rev))
      ((encNat op.val ++ encNat i).length) := by
  have hTag := cvqcPrivate4_tagRun op (encNat i ++ input) rev
  rw [decide_eq_false hOp] at hTag
  have hWire := cvqcPrivate4_fieldRun (.first false) (.tag 0) (cvqcPrivate4_firstSuffix false) i input
    ((cvqcPrivate4_fieldBytes op.val).reverse ++ rev) rfl
  have h := thenRun hTag hWire
  rw [cvqcPrivate4_frame_record]
  simpa [cvqcPrivate4_fieldBytes, cvqcPrivate4_firstSuffix, encNat, unary, List.reverse_append, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private def cvqcPrivate4_twoGateRun (i j : ℕ) (input rev : Str) :
    cvqcPrivate4_Run (cvqcPrivate4_live (.tag 0) ((encNat 4 ++ encNat i ++ encNat j) ++ input) rev)
      (cvqcPrivate4_live (.tag 0) input ((selfDelim (record 4 i j)).reverse ++ rev))
      ((encNat 4 ++ encNat i ++ encNat j).length) := by
  have hTag := cvqcPrivate4_tagRun 4 (encNat i ++ (encNat j ++ input)) rev
  have hFirst := cvqcPrivate4_fieldRun (.first true) .second (cvqcPrivate4_firstSuffix true) i (encNat j ++ input)
    ((cvqcPrivate4_fieldBytes 4).reverse ++ rev) rfl
  have hSecond := cvqcPrivate4_fieldRun .second (.tag 0) [true, false, false] j input
    ((cvqcPrivate4_fieldBytes i).reverse ++ ((cvqcPrivate4_fieldBytes 4).reverse ++ rev)) rfl
  have h := thenRun (thenRun hTag hFirst) hSecond
  rw [cvqcPrivate4_frame_record]
  simpa [cvqcPrivate4_firstSuffix, cvqcPrivate4_fieldBytes, encNat, unary, List.reverse_append, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, show ((4 : Fin 5).val = 4) from rfl] using h

private def cvqcPrivate4_gateRun {n : ℕ} (g : Instr n) (input rev : Str) :
    cvqcPrivate4_Run (cvqcPrivate4_live (.tag 0) (encInstr g ++ input) rev)
      (cvqcPrivate4_live (.tag 0) input ((selfDelim (gateRecord g)).reverse ++ rev)) (encInstr g).length := by
  cases g with
  | h i => exact cvqcPrivate4_oneGateRun 0 (by decide) i.val input rev
  | s i => exact cvqcPrivate4_oneGateRun 1 (by decide) i.val input rev
  | t i => exact cvqcPrivate4_oneGateRun 2 (by decide) i.val input rev
  | x i => exact cvqcPrivate4_oneGateRun 3 (by decide) i.val input rev
  | cnot i j _ => exact cvqcPrivate4_twoGateRun i.val j.val input rev

private def cvqcPrivate4_wordRun {n : ℕ} (gates : List (Instr n)) (rev : Str) :
    cvqcPrivate4_Run (cvqcPrivate4_live (.tag 0) (gates.flatMap encInstr) rev)
      (cvqcPrivate4_live (.tag 0) [] ((tup (gates.map gateRecord)).reverse ++ rev)) (gates.flatMap encInstr).length := by
  induction gates generalizing rev with
  | nil =>
    simpa [tup] using EvalsToInTime.refl (TM2.step cvqcPrivate4_program) (cvqcPrivate4_live (.tag 0) [] rev)
  | cons g gs ih =>
    have h := thenRun (cvqcPrivate4_gateRun g (gs.flatMap encInstr) rev) (ih ((selfDelim (gateRecord g)).reverse ++ rev))
    simpa only [tup, List.map_cons, List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_append] using h

private def cvqcPrivate4_finishRun (out : Str) :
    cvqcPrivate4_Run (cvqcPrivate4_live (.tag 0) [] out.reverse) (cvqcPrivate4_final out) (1 + (out.length + 1)) := by
  let S := cvqcPrivate4_store [] out.reverse []
  have hStart : cvqcPrivate4_Run (cvqcPrivate4_live (.tag 0) [] out.reverse) (cfg .finish S) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate4_program (.tag 0)) none _) = _
    rw [cvqcPrivate4_program, countUnary, stepAux_onPop]
    rfl
  have h := transferExecution cvqcPrivate4_program cvqcPrivate4_Stack.reversed .output .finish .halt rfl (by decide) S
  have hStore : Function.update (Function.update S .reversed []) cvqcPrivate4_Stack.output
      ((S .reversed).reverse ++ S .output) = cvqcPrivate4_store [] [] out := by
    funext k
    cases k <;> simp [S, cvqcPrivate4_store]
  rw [hStore] at h
  simpa [S, cvqcPrivate4_store, cvqcPrivate4_final] using thenRun hStart h

private theorem cvqcPrivate4_outputLength {n : ℕ} (gates : List (Instr n)) :
    (tup (gates.map gateRecord)).length ≤ 5 * (gates.flatMap encInstr).length := by
  have hGate (g : Instr n) : (selfDelim (gateRecord g)).length ≤ 5 * (encInstr g).length := by
    cases g <;> simp [encInstr, encNat, gateRecord, cvqcPrivate4_frame_record, cvqcPrivate4_fieldBytes, unary] <;> omega
  induction gates with
  | nil => simp [tup]
  | cons g gs ih =>
    have h := hGate g
    simp only [tup, List.map_cons, List.flatMap_cons, List.length_append, Nat.mul_add] at *
    omega

private def cvqcPrivate4_totalRun {n : ℕ} (gates : List (Instr n)) :
    let input := gates.flatMap encInstr
    let out := tup (gates.map gateRecord)
    cvqcPrivate4_Run (cvqcPrivate4_live (.tag 0) input []) (cvqcPrivate4_final out) (6 * (input.length + 1)) := by
  have hWord := cvqcPrivate4_wordRun gates []
  rw [List.append_nil] at hWord
  have h := thenRun hWord (cvqcPrivate4_finishRun (tup (gates.map gateRecord)))
  have hLength := cvqcPrivate4_outputLength gates
  exact weaken h (by omega)

/-- Emit normalized gate records for arbitrary layered source circuits. -/
theorem normalizedRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (gates : List (Instr n)), f (gates.flatMap encInstr) = tup (gates.map gateRecord) := by
  let I := (n : ℕ) × List (Instr n)
  let inp (p : I) := p.2.flatMap encInstr
  let out (p : I) := tup (p.2.map gateRecord)
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 6) ^ 2, ∃ cf : cvqcPrivate4_Config,
        (flip bind (TM2.step cvqcPrivate4_program))^[t + 1] (some (cvqcPrivate4_live (.tag 0) (inp p) [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 6 * (L + 1) ≤ (L + 6) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (cvqcPrivate4_totalRun p.2) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp p).length + 6) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, cvqcPrivate4_final (out p), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate4_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate4_program (.tag 0)
    6 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate4_Stack => ([] : Str)) .input (inp p) = cvqcPrivate4_store (inp p) [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate4_live, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n word => hs ⟨n, word⟩⟩

/-- Emit all source instruction records directly from the verifier's published input. -/
theorem normalizedCommonInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = tup (C.circ.flatten.map gateRecord) := by
  obtain ⟨parse, hParse, hp⟩ := CircuitCodeParser.flattenCommonInput_polytime
  obtain ⟨emit, hEmit, he⟩ := normalizedRecords_polytime
  refine ⟨emit ∘ parse, hEmit.comp hParse, fun lam C => ?_⟩
  change emit (parse (commonInput lam C)) = _
  rw [hp, CircuitCodeParser.flattenCode, he]

end QSampVerif.SourceGateRecords

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNTestCoins


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms

private structure cvqcPrivate5_Ranking (A : Type) where
  count : ℕ
  count_pos : 0 < count
  equiv : A ≃ Fin count

private def cvqcPrivate5_rankFin (n : ℕ) (hn : 0 < n) : cvqcPrivate5_Ranking (Fin n) := ⟨n, hn, Equiv.refl _⟩

private def cvqcPrivate5_Ranking.cvqcPrivate5_prod {A B : Type} (a : cvqcPrivate5_Ranking A) (b : cvqcPrivate5_Ranking B) : cvqcPrivate5_Ranking (A × B) :=
  ⟨a.count * b.count, Nat.mul_pos a.count_pos b.count_pos,
    (Equiv.prodCongr a.equiv b.equiv).trans finProdFinEquiv⟩

private def cvqcPrivate5_Ranking.cvqcPrivate5_transport {A B : Type} (a : cvqcPrivate5_Ranking A) (e : B ≃ A) : cvqcPrivate5_Ranking B :=
  ⟨a.count, a.count_pos, e.trans a.equiv⟩

private def cvqcPrivate5_rankBool : cvqcPrivate5_Ranking Bool := ⟨2, by decide, finTwoEquiv.symm⟩

private def cvqcPrivate5_rankQubits (n : ℕ) : cvqcPrivate5_Ranking (Qubits n) :=
  ⟨2 ^ n, pow_pos (by decide) _, bitsEquivFin n⟩

private def cvqcPrivate5_rankAxes (n : ℕ) : cvqcPrivate5_Ranking (Fin n → Axis) :=
  ⟨5 ^ n, pow_pos (by decide) _, finFunctionFinEquiv⟩

private def cvqcPrivate5_commutationProduct : CommutationCoins ≃ Bool × Fin 3 × Fin 3 × Bool × Bool × Bool where
  toFun c := (c.takeSecond, c.row, c.column, c.useColumn, c.consistent, c.secondMarginal)
  invFun
    | (b, r, c, l, t, m) => ⟨b, r, c, l, t, m⟩
  left_inv := by rintro ⟨b, r, c, l, t, m⟩; rfl
  right_inv := by rintro ⟨b, r, c, l, t, m⟩; rfl

private def cvqcPrivate5_rankThree := cvqcPrivate5_rankFin 3 (by decide)
private def cvqcPrivate5_rankFive := cvqcPrivate5_rankFin 5 (by decide)

private def cvqcPrivate5_rankCommutation : cvqcPrivate5_Ranking CommutationCoins :=
  (cvqcPrivate5_rankBool.cvqcPrivate5_prod (cvqcPrivate5_rankThree.cvqcPrivate5_prod (cvqcPrivate5_rankThree.cvqcPrivate5_prod (cvqcPrivate5_rankBool.cvqcPrivate5_prod (cvqcPrivate5_rankBool.cvqcPrivate5_prod cvqcPrivate5_rankBool))))).cvqcPrivate5_transport
    cvqcPrivate5_commutationProduct

private def cvqcPrivate5_rankConjugation : cvqcPrivate5_Ranking ConjugationCoins :=
  let dispatch := cvqcPrivate5_rankThree.cvqcPrivate5_prod (cvqcPrivate5_rankFive.cvqcPrivate5_prod (cvqcPrivate5_rankCommutation.cvqcPrivate5_prod (cvqcPrivate5_rankFin 4 (by decide))))
  let choice := cvqcPrivate5_rankBool.cvqcPrivate5_prod (cvqcPrivate5_rankThree.cvqcPrivate5_prod (cvqcPrivate5_rankBool.cvqcPrivate5_prod cvqcPrivate5_rankBool))
  (dispatch.cvqcPrivate5_prod choice).cvqcPrivate5_transport conjugationProduct

private def cvqcPrivate5_rankClifford (n : ℕ) : cvqcPrivate5_Ranking (CliffordCoins n) :=
  let dispatch := (cvqcPrivate5_rankFin 6 (by decide)).cvqcPrivate5_prod
    (cvqcPrivate5_rankFive.cvqcPrivate5_prod (cvqcPrivate5_rankThree.cvqcPrivate5_prod (cvqcPrivate5_rankThree.cvqcPrivate5_prod (cvqcPrivate5_rankThree.cvqcPrivate5_prod ((cvqcPrivate5_rankFin 2 (by decide)).cvqcPrivate5_prod cvqcPrivate5_rankFive)))))
  let bits := cvqcPrivate5_rankBool.cvqcPrivate5_prod (cvqcPrivate5_rankBool.cvqcPrivate5_prod (cvqcPrivate5_rankBool.cvqcPrivate5_prod (cvqcPrivate5_rankBool.cvqcPrivate5_prod (cvqcPrivate5_rankBool.cvqcPrivate5_prod cvqcPrivate5_rankBool))))
  let mask := cvqcPrivate5_rankQubits (n + 1)
  let words := mask.cvqcPrivate5_prod (mask.cvqcPrivate5_prod ((cvqcPrivate5_rankQubits n).cvqcPrivate5_prod ((cvqcPrivate5_rankAxes (n + 1)).cvqcPrivate5_prod mask)))
  (dispatch.cvqcPrivate5_prod (bits.cvqcPrivate5_prod (words.cvqcPrivate5_prod (cvqcPrivate5_rankCommutation.cvqcPrivate5_prod cvqcPrivate5_rankConjugation)))).cvqcPrivate5_transport (cliffordProduct n)

/-- The exact product of the protocol's finite random choices, with an explicit
mixed-radix indexing and decoding algorithm. -/
def sourceCoinCount : ℕ := (cvqcPrivate5_rankClifford 8).count

theorem sourceCoinCount_pos : 0 < sourceCoinCount := (cvqcPrivate5_rankClifford 8).count_pos

theorem sourceCoinCount_le : sourceCoinCount ≤ 2 ^ 120 := by decide

def sourceCoinEquiv : SourceTestCoins ≃ Fin sourceCoinCount := (cvqcPrivate5_rankClifford 8).equiv

theorem sourceCoinCount_eq_card : sourceCoinCount = Fintype.card SourceTestCoins := by
  simpa using (Fintype.card_congr sourceCoinEquiv).symm

/-- Use a fixed number of fair bits. Modulo reduction and mixed-radix decoding
are computable without enumerating the set of all joint coin choices. -/
def sampleSourceCoins (k : ℕ) (raw : Qubits k) : SourceTestCoins :=
  letI : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
  sourceCoinEquiv.symm (residueTicket (bitsEquivFin k raw))

private theorem cvqcPrivate5_sampleSourceCoins_fiber_card (k : ℕ) (c : SourceTestCoins) :
    letI : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
    Fintype.card {u : Qubits k // sampleSourceCoins k u = c} =
      Fintype.card {j : Fin (2 ^ k) // residueTicket j = sourceCoinEquiv c} := by
  letI : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
  let e := bitsEquivFin k
  let r : {u : Qubits k // sampleSourceCoins k u = c} ≃
      {j : Fin (2 ^ k) // residueTicket j = sourceCoinEquiv c} :=
    e.subtypeEquiv fun u => by
      change sourceCoinEquiv.symm (residueTicket (e u)) = c ↔ _
      rw [Equiv.symm_apply_eq]
  exact Fintype.card_congr r

/-- The fair-bit implementation differs from the ideal independent finite
choices by at most the established modulo-sampling total variation bound. -/
theorem sampleSourceCoins_totalVariation_le (k : ℕ) :
    (1 / 2 : ℝ) * (∑ c : SourceTestCoins,
      |(Fintype.card {u : Qubits k // sampleSourceCoins k u = c} : ℝ) / (2 ^ k : ℕ) -
        1 / Fintype.card SourceTestCoins|) ≤ (sourceCoinCount : ℝ) / (2 * 2 ^ k) := by
  classical
  letI : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
  rw [← sourceCoinCount_eq_card]
  simp only [cvqcPrivate5_sampleSourceCoins_fiber_card]
  let g (j : Fin sourceCoinCount) : ℝ :=
    |(Fintype.card {u : Fin (2 ^ k) // residueTicket u = j} : ℝ) / (2 ^ k : ℕ) - 1 / sourceCoinCount|
  change (1 / 2 : ℝ) * (∑ c, g (sourceCoinEquiv c)) ≤ _
  rw [sourceCoinEquiv.sum_comp g]
  exact residueTicket_totalVariation_le k sourceCoinCount

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMeasurementAxes


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix

/-- Equatorial phase exponents in the order X, Y, Z, F, G. The Z branch
uses computational readout directly. -/
def sourceAxisExponent (w : Fin 5) : ℕ := ![0, 2, 0, 3, 1] w

/-- Alice measures the transposed basis on her EPR half. The F/G/Y branches
need only their phase gate powers and a Hadamard. -/
noncomputable def sourceLocalMeasurement (w : Fin 5) : Matrix Bool Bool ℂ :=
  if w = 2 then 1 else hadamard * gateT ^ sourceAxisExponent w

private theorem cvqcPrivate6_root_exp_form :
    eighthRoot = (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) := by
  have hR : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    nlinarith only [h]
  apply Complex.ext <;> simp [eighthRoot, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Real.cos_pi_div_four,
    Real.sin_pi_div_four, ← Complex.ofReal_inv, hR]

private theorem cvqcPrivate6_root_exp_three :
    eighthRoot ^ 3 = (Real.sqrt 2 : ℂ)⁻¹ * (-1 + Complex.I) := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, eighthRoot_sq, cvqcPrivate6_root_exp_form]
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I_sq

private theorem cvqcPrivate6_sourceScale_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow, one_div]
  congr 1
  exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))

/-- The actual computational readout row on Alice's half produces the
published X/Y/Z/F/G state on Bob's half, with the correct complex orientation. -/
theorem sourceLocalMeasurement_dyad (w : Fin 5) (v : Bool) :
    Matrix.vecMulVec (sourceLocalMeasurement w v) (star (sourceLocalMeasurement w v)) =
      sourceTagState (w, v) := by
  rw [sourceTagState_formula]
  ext a b
  have hScale : ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    simpa only [pow_two] using cvqcPrivate6_sourceScale_sq
  have hSq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hCube : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (Real.sqrt 2 : ℂ)⁻¹ / 2 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, cvqcPrivate6_sourceScale_sq]
    ring
  have hFour : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, cvqcPrivate6_sourceScale_sq]
    norm_num
  have hGate : Complex.exp (Complex.I * Real.pi / 4) = eighthRoot := rfl
  fin_cases w <;> cases v <;> cases a <;> cases b <;>
    simp [sourceLocalMeasurement, sourceAxisExponent, Matrix.vecMulVec_apply, hadamard, gateT, hGate,
      pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG, Matrix.mul_apply, Matrix.diagonal_pow,
      cvqcPrivate6_root_exp_three, eighthRoot_sq, Complex.real_smul, Complex.ofReal_inv,
      Complex.conj_ofReal, Complex.conj_I] <;>
    try simp [cvqcPrivate6_root_exp_form, Complex.conj_ofReal, Complex.conj_I]
  all_goals
    ring_nf <;> (try simp [cvqcPrivate6_sourceScale_sq, hScale, hSq, hCube, hFour, Complex.I_sq]) <;> ring_nf

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeBasisMeasurement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Alice's one-site basis rotation, used before the encrypted computational
readout. The order gives the transposed projector on her EPR half. -/
def aliceAxisWord {n : ℕ} (i : Fin n) (w : Axis) : List (Instr n) :=
  if w = Z then [] else List.replicate (sourceAxisExponent w) (.t i) ++ [.h i]

private theorem cvqcPrivate7_apply1_mul {n : ℕ} (U V : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 U i (apply1 V i ψ) = apply1 (U * V) i ψ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem cvqcPrivate7_hMat_eq : hMat = hadamard := by
  ext a b
  cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv]

private theorem cvqcPrivate7_tMat_eq : tMat = gateT := by
  ext a b
  cases a <;> cases b <;> simp [tMat, gateT]

private theorem cvqcPrivate7_run_t_power {n : ℕ} (i : Fin n) (power : ℕ) (ψ : QState n) :
    runLayer (List.replicate power (.t i)) ψ = apply1 (gateT ^ power) i ψ := by
  induction power generalizing ψ with
  | zero =>
    funext x
    simp [runLayer, apply1, Matrix.one_apply]
  | succ power ih =>
    rw [List.replicate_succ]
    change runLayer (List.replicate power (.t i)) (apply1 tMat i ψ) = _
    rw [ih, cvqcPrivate7_tMat_eq, cvqcPrivate7_apply1_mul, pow_succ]

theorem aliceAxisWord_run {n : ℕ} (i : Fin n) (w : Axis) (ψ : QState n) :
    runLayer (aliceAxisWord i w) ψ = apply1 (sourceLocalMeasurement w) i ψ := by
  by_cases h : w = Z
  · subst w
    change ψ = apply1 1 i ψ
    funext x
    simp [apply1, Matrix.one_apply]
  · have h' : w ≠ (2 : Fin 5) := h
    rw [aliceAxisWord, if_neg h, sourceLocalMeasurement, if_neg h']
    have hAppend (a b : List (Instr n)) : runLayer (a ++ b) ψ = runLayer b (runLayer a ψ) := List.foldl_append ..
    rw [hAppend, cvqcPrivate7_run_t_power]
    change apply1 hMat i (apply1 (gateT ^ sourceAxisExponent w) i ψ) = _
    rw [cvqcPrivate7_hMat_eq, cvqcPrivate7_apply1_mul]

private def cvqcPrivate7_reflectedAxis (w : Axis) : Axis := (conjugateSourceTagLabel (w, false)).1

private def cvqcPrivate7_reflectedSign (w : Axis) : Bool := (conjugateSourceTagLabel (w, false)).2

/-- Bob rotates into the conjugate of Alice's measured basis. Its projector
has the same outcome label as the intended untransposed source observable. -/
def bobAxisWord {n : ℕ} (i : Fin n) (w : Axis) : List (Instr n) :=
  aliceAxisWord i (cvqcPrivate7_reflectedAxis w) ++ (if cvqcPrivate7_reflectedSign w then [.x i] else [])

noncomputable def bobLocalMeasurement (w : Axis) : Matrix Bool Bool ℂ :=
  Matrix.of fun a => sourceLocalMeasurement (cvqcPrivate7_reflectedAxis w) (xor a (cvqcPrivate7_reflectedSign w))

private theorem cvqcPrivate7_reflectedLabel (w : Axis) (b : Bool) :
    (cvqcPrivate7_reflectedAxis w, xor b (cvqcPrivate7_reflectedSign w)) = sourceTagConjugation (w, b) := by
  fin_cases w <;> cases b <;> rfl

theorem bobAxisWord_run {n : ℕ} (i : Fin n) (w : Axis) (ψ : QState n) :
    runLayer (bobAxisWord i w) ψ = apply1 (bobLocalMeasurement w) i ψ := by
  have hAppend (a b : List (Instr n)) : runLayer (a ++ b) ψ = runLayer b (runLayer a ψ) := List.foldl_append ..
  rw [bobAxisWord, hAppend, aliceAxisWord_run]
  cases h : cvqcPrivate7_reflectedSign w
  · simp [h, runLayer, bobLocalMeasurement]
    rfl
  · simp only [if_true]
    change (Instr.x i).apply (apply1 (sourceLocalMeasurement (cvqcPrivate7_reflectedAxis w)) i ψ) =
      apply1 (bobLocalMeasurement w) i ψ
    have hX (φ : QState n) (y : Qubits n) : (Instr.x i).apply φ y = φ (Function.update y i (!(y i))) := by
      cases hY : y i <;> simp [Instr.apply, apply1, xMat, hY]
    funext x
    rw [hX]
    simp only [apply1, Function.update_self, Function.update_idem, bobLocalMeasurement, Matrix.of_apply, h, Bool.xor_true]

/-- The native measured row gives the correct single-qubit Bob effect in all
five bases, including the phase-sensitive F, G and Y axes. -/
theorem bobLocalMeasurement_dyad (w : Axis) (b : Bool) :
    Matrix.vecMulVec (star (bobLocalMeasurement w b)) (bobLocalMeasurement w b) =
      sourceTagState (w, b) := by
  have hStar (v : Bool → ℂ) : Matrix.vecMulVec (star v) v = (Matrix.vecMulVec v (star v)).map star := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [hStar]
  change (Matrix.vecMulVec (sourceLocalMeasurement (cvqcPrivate7_reflectedAxis w) (xor b (cvqcPrivate7_reflectedSign w)))
    (star (sourceLocalMeasurement (cvqcPrivate7_reflectedAxis w) (xor b (cvqcPrivate7_reflectedSign w))))).map star = _
  rw [sourceLocalMeasurement_dyad, cvqcPrivate7_reflectedLabel, sourceTagState_conj]
  exact congrArg sourceTagState (conjugateSourceTagLabel_involutive (w, b))

/-- The nine data qubits can be located anywhere on the persistent prover
core. The fixed response occupies a separate fresh nine-qubit bank. -/
structure BasisLayout (m : ℕ) where
  data : Fin 9 ↪ Fin m
  report : Fin 9 ↪ Fin m
  disjoint : ∀ i j, data i ≠ report j

def axes (b : Basis 9) : Fin 9 → Axis :=
  match b with
  | .pure w => fun _ => w
  | .mixed w => w

private def cvqcPrivate7_gather {m : ℕ} (L : BasisLayout m) : NativeWireGather.Layout m 9 9 where
  input := L.data
  output := L.report
  route := some
  disjoint := L.disjoint

def basisRotations {m : ℕ} (L : BasisLayout m) (b : Basis 9) : Layered m :=
  singletonLayers [((List.finRange 9).flatMap fun i => bobAxisWord (L.data i) (axes b i))]

noncomputable def rotatedBasis {m : ℕ} (L : BasisLayout m) (b : Basis 9) (ψ : QState m) :
    QState m := (List.finRange 9).foldl (fun φ i => apply1 (bobLocalMeasurement (axes b i)) (L.data i) φ) ψ

theorem basisRotations_run {m : ℕ} (L : BasisLayout m) (b : Basis 9) (ψ : QState m) :
    runLayered (basisRotations L b) ψ = rotatedBasis L b ψ := by
  rw [basisRotations, singletonLayers_run]
  unfold rotatedBasis
  change runLayer ((List.finRange 9).flatMap fun i => bobAxisWord (L.data i) (axes b i)) ψ = _
  generalize List.finRange 9 = entries
  induction entries generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    have h : runLayer ((i :: rest).flatMap fun i => bobAxisWord (L.data i) (axes b i)) ψ =
        runLayer (rest.flatMap fun i => bobAxisWord (L.data i) (axes b i))
          (runLayer (bobAxisWord (L.data i) (axes b i)) ψ) := List.foldl_append ..
    rw [h, bobAxisWord_run, ih]
    rfl

theorem rotatedBasis_clean {m : ℕ} (L : BasisLayout m) (b : Basis 9) (ψ : QState m)
    (hClean : ∀ x j, x (L.report j) = true → ψ x = 0) :
    ∀ x j, x (L.report j) = true → rotatedBasis L b ψ x = 0 := by
  unfold rotatedBasis
  generalize List.finRange 9 = entries
  induction entries generalizing ψ with
  | nil => exact hClean
  | cons i rest ih =>
    apply ih
    intro x j hx
    unfold apply1
    apply Finset.sum_eq_zero
    intro bit _
    rw [hClean _ j, mul_zero]
    exact (Function.update_of_ne (L.disjoint i j).symm bit x).trans hx

/-- The native full-basis response writes exactly the nine outcomes into the
fixed physical report bank. -/
def basisCircuit {m : ℕ} (L : BasisLayout m) (b : Basis 9) : Layered m :=
  basisRotations L b ++ NativeWireGather.circuit (cvqcPrivate7_gather L)

theorem basisCircuit_valid {m : ℕ} (L : BasisLayout m) (b : Basis 9) :
    ∀ l ∈ basisCircuit L b, LayerOk l := by
  intro l h
  rcases List.mem_append.mp h with h | h
  · exact singletonLayers_layerOk _ _ h
  · exact NativeWireGather.circuit_valid _ _ h

/-- Load a clean report register with the ordered observed values by a
reversible gather, preserving the underlying projected amplitudes. -/
theorem gatherFresh_run {m n r : ℕ} (G : NativeWireGather.Layout m n r) (ψ : QState m)
    (hClean : ∀ x j, x (G.output j) = true → ψ x = 0) (x : Qubits m) :
    runLayered (NativeWireGather.circuit G) ψ x =
      if x ∘ G.output = NativeWireGather.gathered G x then
        ψ (Steane.replaceBits G.output x (fun _ => false))
      else 0 := by
  classical
  let y := NativeWireGather.gatherBasis G x
  rw [NativeWireGather.run_circuit]
  change ψ y = _
  have hBit (i : Fin r) : y (G.output i) = xor (x (G.output i)) (NativeWireGather.gathered G x i) :=
    NativeWireGather.gatherBasis_output G x i
  by_cases he : x ∘ G.output = NativeWireGather.gathered G x
  · rw [if_pos he]
    congr 1
    funext j
    by_cases hj : ∃ i, G.output i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hBit, Steane.replaceBits_inside]
      have hi := congrFun he i
      change x (G.output i) = NativeWireGather.gathered G x i at hi
      rw [hi]
      cases NativeWireGather.gathered G x i <;> rfl
    · exact (NativeWireGather.gatherBasis_outside G x j hj).trans
        (Steane.replaceBits_outside _ _ _ _ hj).symm
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    apply hClean y i
    rw [hBit]
    change x (G.output i) ≠ NativeWireGather.gathered G x i at hi
    cases hr : x (G.output i) <;> cases hd : NativeWireGather.gathered G x i <;> simp_all

theorem basisCircuit_run {m : ℕ} (L : BasisLayout m) (b : Basis 9) (ψ : QState m)
    (hClean : ∀ x j, x (L.report j) = true → ψ x = 0) (x : Qubits m) :
    runLayered (basisCircuit L b) ψ x =
      if x ∘ L.report = x ∘ L.data then
        rotatedBasis L b ψ (Steane.replaceBits L.report x (fun _ => false)) else 0 := by
  have hAppend (a b : Layered m) : runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..
  rw [basisCircuit, hAppend, basisRotations_run]
  exact gatherFresh_run (cvqcPrivate7_gather L) (rotatedBasis L b ψ) (rotatedBasis_clean L b ψ hClean) x

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeBellMeasurement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate8_pairCount (shifted : Bool) : bellCount 9 shifted = 4 := by cases shifted <;> decide

def pairWire (shifted : Bool) (i : Fin 4) : Fin 9 × Fin 9 :=
  bellRows 9 shifted (Fin.cast (cvqcPrivate8_pairCount shifted).symm i)

private theorem cvqcPrivate8_pair_distinct (shifted : Bool) (i : Fin 4) : (pairWire shifted i).1 ≠ (pairWire shifted i).2 := by
  intro h
  have he := congrArg Fin.val h
  change shifted.toNat + 2 * i.val = shifted.toNat + 2 * i.val + 1 at he
  omega

theorem bellPairs_disjoint (shifted : Bool) {i j : Fin 4} (h : i ≠ j) :
    Disjoint ({(pairWire shifted i).1, (pairWire shifted i).2} : Finset (Fin 9))
      {(pairWire shifted j).1, (pairWire shifted j).2} := by
  simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
  have hFirst (i : Fin 4) : (pairWire shifted i).1.val = shifted.toNat + 2 * i.val := rfl
  have hSecond (i : Fin 4) : (pairWire shifted i).2.val = shifted.toNat + 2 * i.val + 1 := rfl
  intro k hk hj
  rcases hk with rfl | rfl <;> rcases hj with e | e
  all_goals
    have he := congrArg Fin.val e
    simp only [hFirst, hSecond] at he
    have hv := Fin.val_ne_of_ne h
    omega

/-- Clifford rotation for a Bell measurement, reporting XX on the first wire
and ZZ on the second wire. -/
def pairBellWord {m : ℕ} (a b : Fin m) (h : a ≠ b) : List (Instr m) :=
  [.cnot a b h, .h a]

noncomputable def pairBellAmplitude {m : ℕ} (a b : Fin m) (ψ : QState m) (x : Qubits m) : ℂ :=
  ∑ u : Bool, hMat (x a) u * ψ (Function.update (Function.update x a u) b (xor (x b) u))

theorem pairBellWord_run {m : ℕ} (a b : Fin m) (h : a ≠ b) (ψ : QState m) (x : Qubits m) :
    runLayer (pairBellWord a b h) ψ x = pairBellAmplitude a b ψ x := by
  simp [pairBellWord, runLayer, Instr.apply, apply1, cnotState, pairBellAmplitude, Function.update_of_ne h.symm]

private def cvqcPrivate8_word {m : ℕ} (L : BasisLayout m) (shifted : Bool) (i : Fin 4) : List (Instr m) :=
  pairBellWord (L.data (pairWire shifted i).1) (L.data (pairWire shifted i).2) (fun h =>
    cvqcPrivate8_pair_distinct shifted i (L.data.injective h))

def bellRotations {m : ℕ} (L : BasisLayout m) (shifted : Bool) : Layered m :=
  singletonLayers [((List.finRange 4).flatMap (cvqcPrivate8_word L shifted))]

noncomputable def rotatedBell {m : ℕ} (L : BasisLayout m) (shifted : Bool) (ψ : QState m) : QState m :=
  (List.finRange 4).foldl (fun φ i => pairBellAmplitude (L.data (pairWire shifted i).1)
    (L.data (pairWire shifted i).2) φ) ψ

theorem bellRotations_run {m : ℕ} (L : BasisLayout m) (shifted : Bool) (ψ : QState m) :
    runLayered (bellRotations L shifted) ψ = rotatedBell L shifted ψ := by
  rw [bellRotations, singletonLayers_run]
  unfold rotatedBell
  change runLayer ((List.finRange 4).flatMap (cvqcPrivate8_word L shifted)) ψ = _
  generalize List.finRange 4 = jobs
  induction jobs generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    have h : runLayer ((i :: rest).flatMap (cvqcPrivate8_word L shifted)) ψ =
        runLayer (rest.flatMap (cvqcPrivate8_word L shifted)) (runLayer (cvqcPrivate8_word L shifted i) ψ) := List.foldl_append ..
    have hWord : runLayer (cvqcPrivate8_word L shifted i) ψ = pairBellAmplitude (L.data (pairWire shifted i).1)
        (L.data (pairWire shifted i).2) ψ := funext (pairBellWord_run _ _ _ _)
    rw [h, ih, hWord]
    rfl

private theorem cvqcPrivate8_rotatedBell_clean {m : ℕ} (L : BasisLayout m) (shifted : Bool) (ψ : QState m)
    (hClean : ∀ x j, x (L.report j) = true → ψ x = 0) :
    ∀ x j, x (L.report j) = true → rotatedBell L shifted ψ x = 0 := by
  unfold rotatedBell
  generalize List.finRange 4 = jobs
  induction jobs generalizing ψ with
  | nil => exact hClean
  | cons i rest ih =>
    apply ih
    intro x j hx
    unfold pairBellAmplitude
    apply Finset.sum_eq_zero
    intro u _
    rw [hClean _ j, mul_zero]
    rw [Function.update_of_ne (L.disjoint (pairWire shifted i).2 j).symm,
      Function.update_of_ne (L.disjoint (pairWire shifted i).1 j).symm]
    exact hx

/-- The first four output slots carry XX, the next four carry ZZ, and the
ninth slot is unused. This is the verifier's original brick-wall ordering. -/
def bellRoute (shifted : Bool) (j : Fin 9) : Option (Fin 9) :=
  if h : j.val < 4 then some (pairWire shifted ⟨j.val, h⟩).1
  else if h : j.val < 8 then some (pairWire shifted ⟨j.val - 4, by omega⟩).2
  else none

private def cvqcPrivate8_bellGather {m : ℕ} (L : BasisLayout m) (shifted : Bool) : NativeWireGather.Layout m 9 9 where
  input := L.data
  output := L.report
  disjoint := L.disjoint
  route := bellRoute shifted

def bellCircuit {m : ℕ} (L : BasisLayout m) (shifted : Bool) : Layered m :=
  bellRotations L shifted ++ NativeWireGather.circuit (cvqcPrivate8_bellGather L shifted)

theorem bellCircuit_valid {m : ℕ} (L : BasisLayout m) (shifted : Bool) :
    ∀ l ∈ bellCircuit L shifted, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact singletonLayers_layerOk _ _ hl
  · exact NativeWireGather.circuit_valid _ _ hl

theorem bellCircuit_run {m : ℕ} (L : BasisLayout m) (shifted : Bool) (ψ : QState m)
    (hClean : ∀ x j, x (L.report j) = true → ψ x = 0) (x : Qubits m) :
    runLayered (bellCircuit L shifted) ψ x =
      if x ∘ L.report = fun i => ((bellRoute shifted i).map (x ∘ L.data)).getD false then
        rotatedBell L shifted ψ (Steane.replaceBits L.report x (fun _ => false))
      else 0 := by
  have hAppend (a b : Layered m) : runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..
  rw [bellCircuit, hAppend, bellRotations_run]
  exact gatherFresh_run (cvqcPrivate8_bellGather L shifted) _ (cvqcPrivate8_rotatedBell_clean L shifted ψ hClean) x

@[simp] theorem bellRoute_tail (shifted : Bool) : bellRoute shifted (8 : Fin 9) = none := by
  simp [bellRoute]

end QSampVerif.HNTest.NativeMeasurement

end


