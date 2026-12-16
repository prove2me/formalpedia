-- Prove2me | Definitions.hex_0b.hex_55.Def_CVQC_StatePreparation_c38c26c3f8
-- name    : CVQC_StatePreparation_c38c26c3f8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T20:29:37.97096+00:00
-- url     : https://prove2.me/theorems/0b55069f-7d7c-5f60-93da-1cd686f7fdd4
-- title:
--   Marked source counters and remote state preparation calibration
-- statement:
--   - **Source Marked Counter Step.** The four possibilities for an actual retained source substitution.
--   - **Source Counter Marginals.** The common-event simulation needs at most the paper's budget of time–counter events, including the possible absorbing abort bit.
--   - **Source Marked Terminal.** Count the presampled marks at positions already reached. The finite index keeps later reported keeps outside the reserved retained positions.
--   - **RSP Marked Moment Calibration.** The verifier uses a downward-rounded keep probability. Choosing the exponential tilt for that physical probability preserves the paper's moment exponent and the exact tilt balance.
--
--   The corresponding formal source files are [Lem_QSampVerif_SourceMarkedCounterStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceMarkedCounterStep.lean), [Lem_QSampVerif_SourceCounterMarginals](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceCounterMarginals.lean), [Lem_QSampVerif_SourceMarkedTerminal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceMarkedTerminal.lean), [Lem_QSampVerif_RSPMarkedMomentCalibration](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedMomentCalibration.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceMarkedCounterStep.lean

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

import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_16.hex_3c.Def_CVQC_StatePreparation_acb4759610
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceMarkedCounterStep


set_option autoImplicit false

namespace QSampVerif

/-- The four possibilities for an actual retained source substitution. -/
inductive SourceSubstitution (F : Type*) where
  | ideal
  | real
  | abort
  | paired (family : F)
  deriving DecidableEq

/-- Marks continue to be recorded after the stop. The (d)-th marked call
still uses its selected family because the cutoff is read before the call. -/
def sourceSubstitution {F : Type*} (previousMarks budget : ℕ) (marked : Bool) (family : Option F) :
    SourceSubstitution F :=
  if previousMarks < budget then
    if marked then match family with
      | none => .abort
      | some f => .paired f
    else .ideal
  else .real

/-- A recorded attempt carries the actual test bit or, for a retained call,
the private mark, sampled family, coherent G/B flag, and selected side.
The G/B flag is consulted only when a family substitution is active. -/
inductive SourceMarkedReport (F : Type*) where
  | test (win : Bool)
  | keep (marked : Bool) (family : Option F) (bad expectedBad : Bool)

namespace SourceMarkedReport

variable {F : Type*} {n K d : ℕ}

def countedFailure (x : SourceCounters n K d) : SourceMarkedReport F → Bool
  | .test _ => false
  | .keep marked family bad _ =>
      match sourceSubstitution x.marks.val d marked family with
      | .paired _ => bad
      | _ => false

def newAbort (x : SourceCounters n K d) : SourceMarkedReport F → Bool
  | .test _ => false
  | .keep marked family bad expectedBad =>
      match sourceSubstitution x.marks.val d marked family with
      | .abort => true
      | .paired _ => bad != expectedBad
      | _ => false

def marked : SourceMarkedReport F → Bool
  | .test _ => false
  | .keep b _ _ _ => b

def attempt (x : SourceCounters n K d) (o : SourceMarkedReport F) : SourceAttempt :=
  match o with
  | .test b => if b then .testWin else .testLoss
  | .keep .. => if countedFailure x o then .keepFailure else .keep

private theorem cvqcPrivate1_failure_active (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (h : countedFailure x o = true) : marked o = true ∧ x.marks.val < d := by
  cases o with
  | test b => contradiction
  | keep b family bad wanted =>
    by_cases hBelow : x.marks.val < d
    · cases b
      · simp [countedFailure, sourceSubstitution, hBelow] at h
      · exact ⟨rfl, hBelow⟩
    · simp [countedFailure, sourceSubstitution, hBelow] at h

/-- The chronological counter update records the chosen test/keep branch,
the full active G/B outcome, and an absorbing abort without ever counting a
failure beyond the given defect budget. -/
def advance (x : SourceCounters n K d) (o : SourceMarkedReport F) : SourceCounters (n + 1) K d :=
  let inc : Fin (K + 1) := ⟨min K (x.marks.val + (marked o).toNat), Nat.lt_succ_of_le (min_le_left ..)⟩
  let failed : Fin (d + 1) := ⟨min d (x.failures.val + (countedFailure x o).toNat), Nat.lt_succ_of_le (min_le_left ..)⟩
  let abort := x.aborted || newAbort x o
  match o with
  | .test win => ⟨x.tests.succ, if win then x.wins.succ else x.wins.castSucc, x.keeps.castSucc, inc, failed, abort⟩
  | .keep .. => ⟨x.tests.castSucc, x.wins.castSucc, x.keeps.succ, inc, failed, abort⟩

theorem advance_marks (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (hFresh : marked o = true → x.marks.val < K) :
    (advance x o).marks.val = x.marks.val + (marked o).toNat := by
  have ho : (advance x o).marks.val = min K (x.marks.val + (marked o).toNat) := by cases o <;> rfl
  rw [ho, min_eq_right]
  cases hm : marked o
  · simp only [Bool.toNat_false, add_zero]
    exact Nat.le_of_lt_succ x.marks.isLt
  · simpa only [Bool.toNat_true] using Nat.succ_le_of_lt (hFresh hm)

theorem advance_failures (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (hInvariant : x.failures.val ≤ x.marks.val) :
    (advance x o).failures.val = x.failures.val + (countedFailure x o).toNat := by
  have ho : (advance x o).failures.val = min d (x.failures.val + (countedFailure x o).toNat) := by cases o <;> rfl
  rw [ho, min_eq_right]
  cases hf : countedFailure x o
  · simp only [Bool.toNat_false, add_zero]
    exact Nat.le_of_lt_succ x.failures.isLt
  · have hi := (cvqcPrivate1_failure_active x o hf).2
    simp only [Bool.toNat_true]
    omega

theorem advance_failure_invariant (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (hInvariant : x.failures.val ≤ x.marks.val) (hFresh : marked o = true → x.marks.val < K) :
    (advance x o).failures.val ≤ (advance x o).marks.val := by
  rw [advance_failures x o hInvariant, advance_marks x o hFresh]
  cases hf : countedFailure x o
  · simp only [Bool.toNat_false, add_zero]
    exact hInvariant.trans (Nat.le_add_right ..)
  · rw [(cvqcPrivate1_failure_active x o hf).1]
    exact Nat.add_le_add_right hInvariant 1

theorem advance_lawful (x : SourceCounters n K d) (o : SourceMarkedReport F)
    (hInvariant : x.failures.val ≤ x.marks.val) (hFresh : marked o = true → x.marks.val < K) :
    x.Lawful (attempt x o) (advance x o) := by
  have hMarks : x.marks ≤ (advance x o).marks := by
    change x.marks.val ≤ (advance x o).marks.val
    rw [advance_marks x o hFresh]
    omega
  have hAbort : (advance x o).aborted = (x.aborted || newAbort x o) := by cases o <;> rfl
  have hAbsorbing (h : x.aborted = true) : (advance x o).aborted = true := by rw [hAbort, h]; rfl
  have hFailures := advance_failures x o hInvariant
  cases o with
  | test win =>
    cases win
    · exact ⟨rfl, rfl, rfl, hFailures, hMarks, hAbsorbing⟩
    · exact ⟨rfl, rfl, rfl, hFailures, hMarks, hAbsorbing⟩
  | keep marked family bad wanted =>
    cases hf : countedFailure x (.keep marked family bad wanted)
    · have he : attempt x (.keep marked family bad wanted) = .keep := by simp [attempt, hf]
      rw [he]
      exact ⟨rfl, rfl, rfl, by simpa only [hf, Bool.toNat_false] using hFailures, hMarks, hAbsorbing⟩
    · have he : attempt x (.keep marked family bad wanted) = .keepFailure := by simp [attempt, hf]
      rw [he]
      exact ⟨rfl, rfl, rfl, by simpa only [hf, Bool.toNat_true] using hFailures, hMarks, hAbsorbing⟩

end SourceMarkedReport

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceCounterMarginals


set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

private def cvqcPrivate2_sourceCounterTuple (n K d : ℕ) :
    SourceCounters n K d ≃ Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (K + 1) × Fin (d + 1) × Bool where
  toFun x := (x.tests, x.wins, x.keeps, x.marks, x.failures, x.aborted)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv := by rintro ⟨a, b, c, e, f, g⟩; rfl
  right_inv := by rintro ⟨a, b, c, e, f, g⟩; rfl

theorem card_sourceCounters (n K d : ℕ) :
    Fintype.card (SourceCounters n K d) = 2 * (n + 1)^3 * (K + 1) * (d + 1) := by
  rw [Fintype.card_congr (cvqcPrivate2_sourceCounterTuple n K d)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The common-event simulation needs at most the paper's budget of
time–counter events, including the possible absorbing abort bit. -/
theorem sourceCounterEvents_le (N K d : ℕ) (hK : K ≤ N) (hd : d ≤ N) :
    ∑ i ∈ Finset.range N, Fintype.card (SourceCounters i K d) ≤ 2 * (N + 1)^7 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range N, 2 * (N + 1)^3 * (N + 1) * (N + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [card_sourceCounters]
      have hiN := (Finset.mem_range.mp hi).le
      gcongr
    _ = N * (2 * (N + 1)^3 * (N + 1) * (N + 1)) := by simp
    _ ≤ (N + 1) * (2 * (N + 1)^3 * (N + 1) * (N + 1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = 2 * (N + 1)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))

private def cvqcPrivate2_recordedCounterFallback {i K d : ℕ} (x : SourceCounters i K d)
    (a : SourceAttempt) : SourceCounters (i + 1) K d :=
  match a with
  | .keep => ⟨x.tests.castSucc, x.wins.castSucc, x.keeps.succ, x.marks, x.failures, x.aborted⟩
  | _ => ⟨x.tests.succ, x.wins.castSucc, x.keeps.castSucc, x.marks, x.failures, x.aborted⟩

/-- A transition recorder keeps the old counter, attempt tag and new counter.
The normalized law at a given attempt divides by that tag's own mass. -/
noncomputable def recordedCounterDest {K d : ℕ}
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) (y : SourceCounters (i + 1) K d) : ℝ :=
  let z := ∑ u, joint i x a u
  if z = 0 then if y = cvqcPrivate2_recordedCounterFallback x a then 1 else 0 else joint i x a y / z

theorem recordedCounterDest_nonneg {K d : ℕ}
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (h : ∀ i x a y, 0 ≤ joint i x a y) (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt)
    (y : SourceCounters (i + 1) K d) : 0 ≤ recordedCounterDest joint i x a y := by
  unfold recordedCounterDest
  dsimp only
  split
  · split <;> positivity
  · exact div_nonneg (h i x a y) (Finset.sum_nonneg fun z _ => h i x a z)

theorem recordedCounterDest_sum {K d : ℕ}
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) :
    ∑ y, recordedCounterDest joint i x a y = 1 := by
  by_cases h : ∑ y, joint i x a y = 0
  · simp [recordedCounterDest, h]
  · simp only [recordedCounterDest, if_neg h, ← Finset.sum_div, div_self h]

private theorem cvqcPrivate2_recordedCounterDest_mul {K d : ℕ}
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (h : ∀ i x a y, 0 ≤ joint i x a y) (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt)
    (y : SourceCounters (i + 1) K d) :
    (∑ u, joint i x a u) * recordedCounterDest joint i x a y = joint i x a y := by
  let z := ∑ u, joint i x a u
  change z * (if z = 0 then if y = cvqcPrivate2_recordedCounterFallback x a then 1 else 0 else joint i x a y / z) = _
  by_cases hz : z = 0
  · have hy : joint i x a y ≤ z := Finset.single_le_sum (fun u _ => h i x a u) (Finset.mem_univ y)
    rw [hz, zero_mul]
    exact le_antisymm (h i x a y) (hz ▸ hy)
  · rw [if_neg hz, mul_div_cancel₀ _ hz]

private theorem cvqcPrivate2_counterAttemptMass_recorded {K d : ℕ}
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hPos : ∀ i x a y, 0 ≤ joint i x a y)
    (q : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hRate : ∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) (y : SourceCounters (i + 1) K d) :
    mass i x * counterAttemptMass q (w i x) (p i x) (recordedCounterDest joint i x) a y =
      joint i x a y := by
  rw [counterAttemptMass, ← mul_assoc, ← hRate]
  exact cvqcPrivate2_recordedCounterDest_mul joint hPos i x a y

/-- Markovizing the actual joint probability recorder preserves every one-time
counter marginal. The premise for attempt tags is the literal conditional rate
identity, which is still meaningful on counter events of probability zero. -/
theorem sourceCounterMarginals_of_recorded {K d : ℕ}
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hPos : ∀ i x a y, 0 ≤ joint i x a y)
    (hNext : ∀ i y, mass (i + 1) y = ∑ x, eraseCounterAttempt (joint i x) y)
    (q : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hRate : ∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (i : ℕ) :
    runFiniteKernels (mass 0) (sourceCounterKernel q w p (recordedCounterDest joint)) i = mass i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext y
    rw [hNext]
    change (∑ x, runFiniteKernels (mass 0) (sourceCounterKernel q w p (recordedCounterDest joint)) i x *
      sourceCounterKernel q w p (recordedCounterDest joint) i x y) = _
    simp only [ih]
    apply Finset.sum_congr rfl
    intro x _
    simp only [sourceCounterKernel, eraseCounterAttempt, mul_add,
      cvqcPrivate2_counterAttemptMass_recorded mass joint hPos q w p hRate]

private theorem cvqcPrivate2_recordedCounterDest_lawful {K d : ℕ}
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hPos : ∀ i x a y, 0 ≤ joint i x a y)
    (hLegal : ∀ i x a y, joint i x a y ≠ 0 → x.Lawful a y)
    (q : ℝ) (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (hRate : ∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : ∀ i x, mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) (y : SourceCounters (i + 1) K d)
    (h : counterAttemptMass q (w i x) (p i x) (recordedCounterDest joint i x) a y ≠ 0) : x.Lawful a y := by
  by_cases hx : mass i x = 0
  · obtain ⟨hW, hP⟩ := hZero i x hx
    have hSum : ∑ u, joint i x a u = 0 := by rw [hRate, hx, zero_mul]
    have hy : y = cvqcPrivate2_recordedCounterFallback x a := by
      by_contra hne
      exact h (by simp [counterAttemptMass, recordedCounterDest, hSum, hne])
    subst y
    cases a
    · exact ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩
    · exact (h (by simp [counterAttemptMass, counterAttemptRate, hP])).elim
    · exact ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩
    · exact (h (by simp [counterAttemptMass, counterAttemptRate, hW])).elim
  · apply hLegal i x a y
    rw [← cvqcPrivate2_counterAttemptMass_recorded mass joint hPos q w p hRate]
    exact mul_ne_zero hx h

/-- The weighted accepted moment applies directly to normalized recorded
experiments, with an explicit bound on the number of common-event tests. -/
theorem recordedSourceWeightedAcceptedMoment {K d : ℕ} (N : ℕ) (hK : K ≤ N) (hd : d ≤ N)
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
    (hPos : ∀ i x a y, 0 ≤ joint i x a y)
    (hLegal : ∀ i x a y, joint i x a y ≠ 0 → x.Lawful a y)
    (hμ : ∀ x, 0 ≤ mass 0 x) (hμNorm : ∑ x, mass 0 x = 1)
    (hInit : ∀ x, mass 0 x ≠ 0 → x.failures.val = 0)
    (hNext : ∀ i y, mass (i + 1) y = ∑ x, eraseCounterAttempt (joint i x) y)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (q ω r C₀ ε γ L s v δ : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hw : ∀ i x, w i x ∈ Set.Icc 0 1) (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    (hRate : ∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : ∀ i x, mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (hApprox : ∀ i < N, ∀ x, γ ≤ mass i x → w i x ≤ ω + ε ∧ p i x ≤ r * C₀ * (ω - w i x) + r * ε)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * C₀ * (Real.exp s - 1) ≤ L) (hBalance : (1 - q) * v = 2 * q * L) :
    ∑ x, mass N x * sourceAcceptedPayoff ω s (δ * N) x ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) + Real.exp (s * d) * (((2 * (N + 1)^7 : ℕ) : ℝ) * γ + 2 * N * ε) := by
  have hEx := sourceCounterMarginals_of_recorded mass joint hPos hNext q w p hRate
  rw [← hEx N]
  apply sourceWeightedAcceptedMoment N (2 * (N + 1)^7) (mass 0) hμ hμNorm hInit w p
    (recordedCounterDest joint) q ω r C₀ ε γ L s v δ hq hω hr hC hε hγ hw hp
    (recordedCounterDest_nonneg joint hPos) (recordedCounterDest_sum joint)
    (cvqcPrivate2_recordedCounterDest_lawful mass joint hPos hLegal q w p hRate hZero)
    (sourceCounterEvents_le N K d hK hd) _ hs hv hvLog hCost hBalance
  intro i hi x hx
  exact hApprox i hi x (by simpa only [hEx i] using hx)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceMarkedTerminal


set_option autoImplicit false

namespace QSampVerif.SourceCounters

open scoped BigOperators

/-- Count the presampled marks at positions already reached. The finite
index keeps later reported keeps outside the reserved retained positions. -/
def tapeCount {K : ℕ} (tape : Fin K → Bool) (keeps : ℕ) : ℕ :=
  ∑ i : Fin K, if i.val < keeps then (tape i).toNat else 0

theorem tapeCount_le {K : ℕ} (tape : Fin K → Bool) (keeps : ℕ) : tapeCount tape keeps ≤ K :=
  calc
    _ ≤ ∑ _ : Fin K, 1 := Finset.sum_le_sum fun i _ => by
      split_ifs
      · cases tape i <;> decide
      · exact Nat.zero_le 1
    _ = K := by simp

def nextTapeMark {K : ℕ} (tape : Fin K → Bool) (keeps : ℕ) : Bool :=
  if h : keeps < K then tape ⟨keeps, h⟩ else false

theorem tapeCount_succ {K : ℕ} (tape : Fin K → Bool) (keeps : ℕ) :
    tapeCount tape (keeps + 1) = tapeCount tape keeps + (nextTapeMark tape keeps).toNat := by
  unfold tapeCount nextTapeMark
  by_cases h : keeps < K
  · have hSum : (∑ i : Fin K, if i = ⟨keeps, h⟩ then (tape i).toNat else 0) =
        (tape ⟨keeps, h⟩).toNat := by simp
    rw [dif_pos h, ← hSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = ⟨keeps, h⟩
    · subst i
      simp
    · have hne : i.val ≠ keeps := fun he => hi (Fin.ext he)
      have hin : i.val < keeps + 1 ↔ i.val < keeps := by omega
      simp [hi, hin]
  · rw [dif_neg h]
    simp only [Bool.toNat_false, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    rw [if_pos (by omega), if_pos (by omega)]

theorem tapeCount_zero {K : ℕ} (tape : Fin K → Bool) : tapeCount tape 0 = 0 := by
  simp [tapeCount]

/-- Chronological recording reads precisely the mark at the next retained
position. The equality persists on both test and keep histories. -/
theorem advance_marks_eq_tapeCount {F : Type*} {n K d : ℕ}
    (old : SourceCounters n K d) (tape : Fin K → Bool) (r : SourceMarkedReport F)
    (hOld : old.marks.val = tapeCount tape old.keeps.val)
    (hMark : match r with
      | .test _ => True
      | .keep marked _ _ _ => marked = nextTapeMark tape old.keeps.val) :
    (r.advance old).marks.val = tapeCount tape (r.advance old).keeps.val := by
  cases r with
  | test win =>
    change min K (old.marks.val + 0) = tapeCount tape old.keeps.val
    rw [add_zero, hOld, min_eq_right (tapeCount_le _ _)]
  | keep marked family bad expected =>
    change marked = nextTapeMark tape old.keeps.val at hMark
    change min K (old.marks.val + marked.toNat) = tapeCount tape (old.keeps.val + 1)
    rw [hOld, hMark, ← tapeCount_succ, min_eq_right (tapeCount_le _ _)]

/-- At the terminal shortage check, the dummy retained positions record
their unused marks and contribute no additional counted failures. -/
def completeDummyKeeps {n K d : ℕ} (old : SourceCounters n K d) (tape : Fin K → Bool) :
    SourceCounters n K d :=
  { old with marks := ⟨tapeCount tape K, Nat.lt_succ_of_le (tapeCount_le tape K)⟩
             aborted := old.aborted || decide (old.keeps.val < K) }

theorem completeDummyKeeps_marks {n K d : ℕ} (old : SourceCounters n K d) (tape : Fin K → Bool)
    (hOld : old.marks.val = tapeCount tape old.keeps.val) :
    (completeDummyKeeps old tape).marks.val = old.marks.val +
      ∑ i : Fin K, if old.keeps.val ≤ i.val then (tape i).toNat else 0 := by
  change tapeCount tape K = _
  rw [hOld]
  unfold tapeCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos i.isLt]
  by_cases h : i.val < old.keeps.val
  · simp [h, h.not_ge]
  · simp [h, Nat.le_of_not_gt h]

theorem completeDummyKeeps_failure_and_abort {n K d : ℕ} (old : SourceCounters n K d) (tape : Fin K → Bool) :
    (completeDummyKeeps old tape).failures = old.failures ∧
    ((completeDummyKeeps old tape).aborted = true ↔ old.aborted = true ∨ old.keeps.val < K) := by
  simp [completeDummyKeeps]

end QSampVerif.SourceCounters

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedMomentCalibration


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

private theorem cvqcPrivate4_rspAttemptCount_eq_ceil (C₀ K d : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    rspAttemptCount C₀ K d = ⌈4 * (K : ℝ) / rspKeepProbability C₀ K d⌉₊ := by
  let D := rspKeepDenominator C₀ K d
  have hD : (0 : ℝ) < D := by
    exact_mod_cast (pow_pos (rspCalibrationNumerator_pos C₀ K d hC hd hdK) 2)
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hd3 : 0 < d^3 := pow_pos hd _
  have hdR : (0 : ℝ) < (d^3 : ℕ) := by exact_mod_cast hd3
  have hRatio : 4 * (K : ℝ) / rspKeepProbability C₀ K d =
      ((4 * D : ℕ) : ℝ) / ((d^3 : ℕ) : ℝ) := by
    change 4 * (K : ℝ) / (((K * d^3 : ℕ) : ℝ) / D) = _
    rw [Nat.cast_mul,div_div_eq_mul_div]
    push_cast at hdR ⊢
    field_simp [hK.ne',hD.ne',hdR.ne']
  rw [hRatio]
  change (4 * D) ⌈/⌉ d^3 = ⌈((4 * D : ℕ) : ℝ) / ((d^3 : ℕ) : ℝ)⌉₊
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_smul (α := ℕ) (β := ℕ) hd3).2
    have h := (div_le_iff₀ hdR).mp (Nat.le_ceil (((4 * D : ℕ) : ℝ) / ((d^3 : ℕ) : ℝ)))
    change 4 * D ≤ d^3 * ⌈((4 * D : ℕ) : ℝ) / ((d^3 : ℕ) : ℝ)⌉₊
    exact_mod_cast (h.trans_eq (mul_comm _ _))
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hdR).mpr
    have h : 4 * D ≤ d^3 * ((4 * D) ⌈/⌉ d^3) :=
      (ceilDiv_le_iff_le_smul (α := ℕ) (β := ℕ) hd3).mp le_rfl
    exact_mod_cast (h.trans_eq (Nat.mul_comm _ _))

/-- The verifier uses a downward-rounded keep probability. Choosing
the exponential tilt for that physical probability preserves the
paper's moment exponent and the exact tilt balance. -/
theorem rspMarkedMomentCalibration (C₀ K d bits : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    let β : ℝ := d / K
    let r := β / 2
    let s := 2 * Real.log (128 * 63 / β)
    let L := (C₀ : ℝ) * (8192 * 63^2 / β - β / 2)
    let u := (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits
    let v := 2 * u * L / (1-u)
    let δ := rspScoreTolerance C₀ K d
    let N : ℝ := rspAttemptCount C₀ K d
    u ∈ Set.Icc 0 1 ∧ 0 ≤ s ∧ 0 ≤ v ∧ v ≤ Real.log 2 ∧
      r * C₀ * (Real.exp s - 1) = L ∧ (1-u)*v = 2*u*L ∧
      v*δ*N + N*v^2/8 ≤ (101 / 100 : ℝ)*d := by
  intro β r s L u v δ N
  let q := rspKeepProbability C₀ K d
  let vExact := 2 * q * L / (1-q)
  have hCr : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC
  have hC63 : (1 : ℝ) ≤ 63 := by norm_num
  have hParams := rspAttemptParameters_exact C₀ K d hC hd hdK
  have hScale : (rspCalibrationScale : ℝ) = 8192 * 63^2 := by norm_num [rspCalibrationScale]
  have hQ : q = β / (4*L^2) := by simpa only [q,β,L,hScale] using hParams.2.1
  have hδ : δ = β / (16*L) := by simpa only [δ,β,L,hScale] using hParams.2.2
  have hN : rspAttemptCount C₀ K d = ⌈4 * (K : ℝ) / q⌉₊ := cvqcPrivate4_rspAttemptCount_eq_ceil C₀ K d hC hd hdK
  have hUQ : u ≤ q := (rspKeepThreshold_error C₀ K d bits hC hd hdK).1
  have hU : 0 ≤ u := by unfold u; positivity
  have hExact := sourceMoment_parameter_bounds K d hd hdK C₀ 63 hCr hC63
  change 0 < β / (4*L^2) ∧ β / (4*L^2) ≤ ((2 : ℝ)^26)⁻¹ ∧
    0 ≤ 2 * (β / (4*L^2)) * L / (1-β / (4*L^2)) ∧ _ at hExact
  rw [← hQ] at hExact
  obtain ⟨_hQPos,hQSmall,_hVExact,hVSmall,hVLog,hExponent⟩ := hExact
  have hQOne : q < 1 := hQSmall.trans_lt (by norm_num)
  have hUOne : u < 1 := hUQ.trans_lt hQOne
  have hBeta : 0 < β := div_pos (by exact_mod_cast hd) (by exact_mod_cast hd.trans_le hdK)
  have hBetaOne : β ≤ 1 := (div_le_one (by exact_mod_cast hd.trans_le hdK)).mpr (by exact_mod_cast hdK)
  have hL : 0 ≤ L := by
    have hLarge : (8192 : ℝ) ≤ 8192 * 63^2 / β := (le_div_iff₀ hBeta).mpr (by nlinarith only [hBetaOne])
    have hInterior : 0 ≤ (8192 : ℝ) * 63^2 / β - β/2 := by linarith only [hLarge,hBetaOne]
    exact mul_nonneg (Nat.cast_nonneg _) hInterior
  have hV : 0 ≤ v := div_nonneg (by positivity) (sub_nonneg.mpr hUOne.le)
  have hVLe : v ≤ vExact := by
    unfold v vExact
    apply div_le_div₀ (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUQ (by norm_num)) hL
    · exact sub_pos.mpr hQOne
    · exact sub_le_sub_left hUQ 1
  have hTilt := stopped_high_defect_parameter_bound K d hd hdK 63 C₀ 0 hC63
    (by positivity : (0 : ℝ) ≤ (101 / 100 : ℝ) * d)
  have hBalance : (1-u)*v = 2*u*L := by
    unfold v
    field_simp [ne_of_gt (sub_pos.mpr hUOne)]
  refine ⟨⟨hU,hUOne.le⟩,hTilt.1,hV,hVLe.trans hVLog,hTilt.2.1,hBalance,?_⟩
  have hδPos : 0 ≤ δ := by unfold δ rspScoreTolerance; positivity
  have hNPos : 0 ≤ N := Nat.cast_nonneg _
  have hMono := add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVLe hδPos) hNPos)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hVLe 2) hNPos) (by norm_num : (0 : ℝ) ≤ 8))
  apply hMono.trans
  change vExact * δ * (rspAttemptCount C₀ K d : ℝ) +
    (rspAttemptCount C₀ K d : ℝ) * vExact^2 / 8 ≤ _
  rwa [hN,hδ]

end QSampVerif.HNTest

end


