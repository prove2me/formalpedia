-- Prove2me | Definitions.hex_73.hex_52.Def_RNotes_PartII_Chapter04_Entry_4_3_9
-- name    : RNotes_PartII_Chapter04_Entry_4_3_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:12:40.545877+00:00
-- url     : https://prove2.me/theorems/7352e62b-87b4-57c7-a571-707548d89f88
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_9
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 106 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_9 of the rnote repository at ff7e780a.

import Definitions.hex_4f.hex_f3.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Limit
import Definitions.hex_e4.hex_62.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.9

The denominator on the left of the printed display is not compatible with
the proof that follows it.  In Sills' notation the proof identifies
`F_{2,3,2}(a / q, q)` with `Q_{2,3,2}(a / q, q)`.  After the elementary
parameter shift this gives `(a*q^2;q^2)_n`, whereas the display prints
`(a*q;q^2)_n`.

The corrected theorem below uses the shifted denominator.  Its proof reuses
the `(d,k)=(2,3)` Bailey pair already formalized for Entry 4.3.1 and supplies
the contiguous `F_2`/`Q_2` bridge used in the source proof.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_9

open RNotes Filter Topology
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2000000

/-- Candidate ledger metadata for Andrews--Berndt, Part II, Entry 4.3.9.

Exact source ID: `AB-LN-P2-C04-ENTRY-04.03.09-P01`.  Locators are kept
separate: notebook page 27; the displayed identity is on printed page 94 /
one-based full-volume PDF page 102, and the proof continues on printed pages
94--96 / PDF pages 102--104.  The source kind is a printed analytic identity
with a
source/proof transcription discrepancy.  Literally, `a` is arbitrary
complex, `q` is on the Chapter 4 disk `‖q‖ < 1`, and `n` ranges over `ℕ`;
the printed left denominator is `(a*q;q^2)_n`, while the right summand uses
`(a*q;q^2)_n` in its numerator and `(q^2;q^2)_n` in its denominator.

Status: `SOURCE-FALSE` as a proof-compatible equation: the displayed left
denominator `(a*q;q^2)_n` differs from the denominator `(a*q^2;q^2)_n`
produced by the proof's parameter substitution.  `literalStatement`
retains the printed formula, and `correctedStatement` records the separate
proof-produced correction.  This records the discrepancy without claiming
an official published erratum and without changing the existing proofs. -/
def candidateSourceId : String :=
  "AB-LN-P2-C04-ENTRY-04.03.09-P01"

/-- The Chapter 4 convergence disk. -/
def sourceDomain (_a q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand exactly as printed.  The parameter of the second finite
product is the defective `a*q`. -/
noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (a * q) (q ^ 2) n)

/-- The left summand obtained from the proof's substitution
`A = a/q` in `F_{2,3,2}(A,q)`. -/
noncomputable def correctedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)

/-- The right summand, which is printed consistently with
`Q_{2,3,2}(a/q,q)`. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      Upstream.finiteQPoch (a * q) (q ^ 2) n *
      (1 - a ^ 2 * q ^ (8 * n + 2)) *
      a ^ (3 * n) * q ^ (7 * n ^ 2) /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

noncomputable def literalLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a q n

noncomputable def correctedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, correctedLeftTerm a q n

noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- The false equation as printed. -/
def literalStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q * literalLeftSeries a q =
    rightSeries a q

/-- The formula obtained by following the source proof literally. -/
def correctedStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q * correctedLeftSeries a q =
    rightSeries a q

/-- The odd part of the printed global product. -/
noncomputable def oddInfinity (a q : ℂ) : ℂ :=
  qPochhammerInfinity (a * q) (q ^ 2)

/-- The even tail remaining after the corrected finite prefix. -/
noncomputable def evenTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (a * q ^ (2 * n + 2)) (q ^ 2)

/-- Minimal all-parameter clearing of the corrected left summand. -/
noncomputable def clearedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) * oddInfinity a q * evenTail a q n /
    Upstream.finiteQPoch q q n

noncomputable def clearedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedLeftTerm a q n

/-- Globally meaningful corrected identity. -/
def clearedStatement (a q : ℂ) : Prop :=
  clearedLeftSeries a q = rightSeries a q

/-- Ordinary quotient semantics for the printed left series. -/
def literalDomain (a q : ℂ) : Prop :=
  sourceDomain a q ∧
    ∀ n : ℕ, Upstream.finiteQPoch (a * q) (q ^ 2) n ≠ 0

/-- Ordinary quotient semantics for the corrected left series. -/
def correctedDomain (a q : ℂ) : Prop :=
  sourceDomain a q ∧
    ∀ n : ℕ, Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n ≠ 0

/-- The source's parameter sentence does not ensure that its displayed
finite denominators are nonzero. -/
theorem source_denominator_failure :
    sourceDomain 2 (1 / 2) ∧
      Upstream.finiteQPoch ((2 : ℂ) * (1 / 2))
        ((1 / 2 : ℂ) ^ 2) 1 = 0 := by
  constructor
  · norm_num [sourceDomain, Complex.norm_real]
  · norm_num [Upstream.finiteQPoch]

/-- Even at an entirely regular rational parameter, the printed summand is
not the summand produced by the source proof's substitution.  This records
the transcription mismatch without claiming that the source published an
official erratum. -/
theorem printed_left_term_differs_from_proof_term :
    literalLeftTerm (1 / 2) (1 / 2) 1 ≠
      correctedLeftTerm (1 / 2) (1 / 2) 1 := by
  norm_num [literalLeftTerm, correctedLeftTerm, Upstream.finiteQPoch]

/-! ## Source-neutral `F` and `Q` series -/

/-- Sills' `F_{2,3,1}(A,q)`. -/
noncomputable def f1Term (A q : ℂ) (n : ℕ) : ℂ :=
  A ^ n * q ^ (n ^ 2 + 2 * n) /
    (Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
      Upstream.finiteQPoch q q n)

/-- Sills' `F_{2,3,2}(A,q)`. -/
noncomputable def f2Term (A q : ℂ) (n : ℕ) : ℂ :=
  A ^ n * q ^ (n ^ 2 + n) /
    (Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
      Upstream.finiteQPoch q q n)

/-- Sills' `F_{2,3,3}(A,q)`. -/
noncomputable def f3Term (A q : ℂ) (n : ℕ) : ℂ :=
  A ^ n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch (A * q) (q ^ 2) n *
      Upstream.finiteQPoch q q n)

noncomputable def f1Series (A q : ℂ) : ℂ := ∑' n : ℕ, f1Term A q n
noncomputable def f2Series (A q : ℂ) : ℂ := ∑' n : ℕ, f2Term A q n
noncomputable def f3Series (A q : ℂ) : ℂ := ∑' n : ℕ, f3Term A q n

/-- Regular locus for Sills' three `F` series. -/
def fRegularDomain (A q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ qPochhammerInfinity (A * q) (q ^ 2) ≠ 0

private theorem finiteQPoch_ne_zero_of_infinity439
    (z Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinf : qPochhammerInfinity z Q ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch z Q n ≠ 0 := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift z Q hQ n
  intro hz
  apply hinf
  rw [hsplit, hz, zero_mul]

private theorem fKernel_summable
    (A q : ℂ) (e : ℕ → ℕ) (s : ℕ)
    (hq : ‖q‖ < 1)
    (hAinf : qPochhammerInfinity (A * q) (q ^ 2) ≠ 0)
    (he : ∀ n : ℕ, n ^ 2 ≤ e n) :
    Summable (fun n : ℕ =>
      A ^ n * q ^ (e n) /
        (Upstream.finiteQPoch (A * q) (q ^ 2) (n + s) *
          Upstream.finiteQPoch q q n)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (A * q) (q ^ 2) hq2 hAinf
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  let K : ℝ := ‖A‖
  let D : ℝ := Ca * Cq
  have hK0 : 0 ≤ K := norm_nonneg A
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hweight : ‖q‖ ^ (e n) ≤ ‖q‖ ^ (n ^ 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
  simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
  have h1 :
      ‖A‖ ^ n * ‖q‖ ^ (e n) ≤ K ^ n * ‖q‖ ^ (n ^ 2) := by
    dsimp [K]
    gcongr
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
  have h2 := mul_le_mul h1 (hCa (n + s)) (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul h2 (hCq n) (norm_nonneg _) (by positivity)
  convert h3 using 1 <;> (try rfl) <;> (try dsimp [D]) <;> ring

theorem f1Term_summable (A q : ℂ) (h : fRegularDomain A q) :
    Summable (f1Term A q) := by
  change Summable (fun n : ℕ => A ^ n * q ^ (n ^ 2 + 2 * n) /
    (Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
      Upstream.finiteQPoch q q n))
  simpa only using fKernel_summable A q
    (fun n => n ^ 2 + 2 * n) 1 h.1 h.2
      (fun n => Nat.le_add_right (n ^ 2) (2 * n))

theorem f2Term_summable (A q : ℂ) (h : fRegularDomain A q) :
    Summable (f2Term A q) := by
  change Summable (fun n : ℕ => A ^ n * q ^ (n ^ 2 + n) /
    (Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
      Upstream.finiteQPoch q q n))
  simpa only using fKernel_summable A q
    (fun n => n ^ 2 + n) 1 h.1 h.2
      (fun n => Nat.le_add_right (n ^ 2) n)

theorem f3Term_summable (A q : ℂ) (h : fRegularDomain A q) :
    Summable (f3Term A q) := by
  change Summable (fun n : ℕ => A ^ n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch (A * q) (q ^ 2) n *
      Upstream.finiteQPoch q q n))
  simpa only [Nat.add_zero] using fKernel_summable A q
    (fun n => n ^ 2) 0 h.1 h.2 (fun n => le_rfl)

theorem fRegularDomain_shift (A q : ℂ) (h : fRegularDomain A q) :
    fRegularDomain (A * q ^ 2) q := by
  refine ⟨h.1, ?_⟩
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hs := qPochhammerInfinity_eq_finite_mul_shift
    (A * q) (q ^ 2) hq2 1
  have hprod :
      Upstream.finiteQPoch (A * q) (q ^ 2) 1 *
          qPochhammerInfinity ((A * q) * (q ^ 2) ^ 1) (q ^ 2) ≠ 0 := by
    rw [← hs]
    exact h.2
  have htail := right_ne_zero_of_mul hprod
  convert htail using 1 <;> (try rfl) <;> ring

/-! ## The `F_3-F_2` contiguous relation -/

noncomputable def fCatalystTerm (A q : ℂ) (n : ℕ) : ℂ :=
  A ^ (n + 1) * q ^ (n ^ 2 + 3 * n + 1) /
    (Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
      Upstream.finiteQPoch q q n)

noncomputable def fRecurrenceMiddleTerm (A q : ℂ) (n : ℕ) : ℂ :=
  A ^ (n + 1) * q ^ (n ^ 2 + 2 * n + 1) /
    (Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
      Upstream.finiteQPoch q q n)

noncomputable def fRecurrenceFirstTerm (A q : ℂ) (n : ℕ) : ℂ :=
  fRecurrenceMiddleTerm A q n * (1 - q ^ n)

noncomputable def fRecurrenceBackTerm (A q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
      A ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
          Upstream.finiteQPoch q q n)

theorem fCatalystTerm_summable
    (A q : ℂ) (h : fRegularDomain A q) :
    Summable (fCatalystTerm A q) := by
  have hk := fKernel_summable A q (fun n => n ^ 2 + 3 * n + 1) 1
    h.1 h.2 (fun n => by (try dsimp); omega)
  have hm := hk.mul_left A
  apply hm.congr
  intro n
  unfold fCatalystTerm
  rw [pow_succ]
  ring

theorem fRecurrenceMiddleTerm_summable
    (A q : ℂ) (h : fRegularDomain A q) :
    Summable (fRecurrenceMiddleTerm A q) := by
  have hk := fKernel_summable A q (fun n => n ^ 2 + 2 * n + 1) 1
    h.1 h.2 (fun n => by (try dsimp); omega)
  have hm := hk.mul_left A
  apply hm.congr
  intro n
  unfold fRecurrenceMiddleTerm
  rw [pow_succ]
  ring

theorem fRecurrenceFirstTerm_summable
    (A q : ℂ) (h : fRegularDomain A q) :
    Summable (fRecurrenceFirstTerm A q) := by
  have hm := fRecurrenceMiddleTerm_summable A q h
  have hc := fCatalystTerm_summable A q h
  have heq : ∀ n : ℕ,
      fRecurrenceFirstTerm A q n =
        fRecurrenceMiddleTerm A q n - fCatalystTerm A q n := by
    intro n
    unfold fRecurrenceFirstTerm fRecurrenceMiddleTerm fCatalystTerm
    rw [show q ^ (n ^ 2 + 3 * n + 1) =
        q ^ (n ^ 2 + 2 * n + 1) * q ^ n by
      rw [show n ^ 2 + 3 * n + 1 =
        (n ^ 2 + 2 * n + 1) + n by omega, pow_add]]
    ring
  exact (hm.sub hc).congr (fun n => (heq n).symm)

@[simp] theorem fRecurrenceFirstTerm_zero (A q : ℂ) :
    fRecurrenceFirstTerm A q 0 = 0 := by
  simp [fRecurrenceFirstTerm]

theorem fRecurrenceFirst_succ_eq_scaled_f1Term
    (A q : ℂ) (h : fRegularDomain A q) (n : ℕ) :
    fRecurrenceFirstTerm A q (n + 1) =
      (A ^ 2 * q ^ 4 / (1 - A * q)) *
        f1Term (A * q ^ 2) q n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hp (m : ℕ) : Upstream.finiteQPoch (A * q) (q ^ 2) m ≠ 0 :=
    finiteQPoch_ne_zero_of_infinity439 (A * q) (q ^ 2) hq2 h.2 m
  have he (m : ℕ) : Upstream.finiteQPoch q q m ≠ 0 :=
    finiteEulerPochhammer_ne_zero q h.1 m
  have hhead : 1 - A * q ≠ 0 := by
    have hz := hp 1
    simpa [Upstream.finiteQPoch] using hz
  have hefactor : 1 - q ^ (n + 1) ≠ 0 := by
    have hz := he (n + 1)
    rw [Upstream.finiteQPoch_succ] at hz
    have hf := right_ne_zero_of_mul hz
    simpa [pow_succ, mul_comm] using hf
  have hprefix :
      (1 - A * q) *
          Upstream.finiteQPoch (A * q ^ 3) (q ^ 2) (n + 1) =
        Upstream.finiteQPoch (A * q) (q ^ 2) (n + 2) := by
    have hs := finiteQPoch_parameter_shift (A * q) (q ^ 2) (n + 1)
    have hsucc :
        Upstream.finiteQPoch (A * q) (q ^ 2) (n + 2) =
          Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
            (1 - (A * q) * (q ^ 2) ^ (n + 1)) := by
      convert Upstream.finiteQPoch_succ (A * q) (q ^ 2) (n + 1) using 1 <;> (try rfl) <;>
        omega
    calc
      _ = (1 - (A * q) * (q ^ 2) ^ (n + 1)) *
          Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) := by
            convert hs using 1 <;> (try rfl) <;> ring
      _ = _ := by rw [hsucc]; ring
  unfold fRecurrenceFirstTerm fRecurrenceMiddleTerm f1Term
  rw [show (A * q ^ 2) * q = A * q ^ 3 by ring, ← hprefix,
    Upstream.finiteQPoch_succ,
    show Upstream.finiteQPoch q q (n + 1) =
        Upstream.finiteQPoch q q n * (1 - q * q ^ n) by
      exact Upstream.finiteQPoch_succ q q n]
  have hefactor' : 1 - q * q ^ n ≠ 0 := by
    convert hefactor using 1 <;> (try rfl)
    rw [pow_succ]
    ring
  field_simp [hhead, he n, hefactor']
  rw [show (A * q ^ 2) ^ n = A ^ n * q ^ (2 * n) by
    rw [mul_pow, ← pow_mul]]
  rw [show (n + 1) ^ 2 + 2 * (n + 1) + 1 = n ^ 2 + 4 * n + 4 by ring]
  rw [show q ^ (n ^ 2 + 4 * n + 4) =
      q ^ 4 * q ^ (2 * n) * q ^ (n ^ 2 + 2 * n) by
    rw [← pow_add, ← pow_add]
    congr 1
    omega]
  ring

theorem fRecurrenceFirst_add_catalyst
    (A q : ℂ) (n : ℕ) :
    fRecurrenceFirstTerm A q n + fCatalystTerm A q n =
      fRecurrenceMiddleTerm A q n := by
  unfold fRecurrenceFirstTerm fCatalystTerm fRecurrenceMiddleTerm
  rw [show q ^ (n ^ 2 + 3 * n + 1) =
      q ^ (n ^ 2 + 2 * n + 1) * q ^ n by
    rw [show n ^ 2 + 3 * n + 1 =
      (n ^ 2 + 2 * n + 1) + n by omega, pow_add]]
  ring

theorem fRecurrenceBack_succ_eq_middle
    (A q : ℂ) (n : ℕ) :
    fRecurrenceBackTerm A q (n + 1) = fRecurrenceMiddleTerm A q n := by
  rw [show n + 1 = Nat.succ n by omega]
  simp only [fRecurrenceBackTerm]
  unfold fRecurrenceMiddleTerm
  rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]

private theorem sub_eq_sub_mul_inv_add_mul_inv
    (C X t : ℂ) (h : 1 - t ≠ 0) :
    C - X = C - X * (1 - t)⁻¹ + (t * X) * (1 - t)⁻¹ := by
  field_simp [h]
  ring

theorem fRecurrenceBack_eq_difference_add_catalyst
    (A q : ℂ) (h : fRegularDomain A q) (n : ℕ) :
    fRecurrenceBackTerm A q n =
      (f3Term A q n - f2Term A q n) + fCatalystTerm A q n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hp (m : ℕ) : Upstream.finiteQPoch (A * q) (q ^ 2) m ≠ 0 :=
    finiteQPoch_ne_zero_of_infinity439 (A * q) (q ^ 2) hq2 h.2 m
  have he (m : ℕ) : Upstream.finiteQPoch q q m ≠ 0 :=
    finiteEulerPochhammer_ne_zero q h.1 m
  have hhead : 1 - A * q ≠ 0 := by
    have hz := hp 1
    simpa [Upstream.finiteQPoch] using hz
  cases n with
  | zero =>
      norm_num [fRecurrenceBackTerm, f3Term, f2Term, fCatalystTerm,
        Upstream.finiteQPoch]
      field_simp [hhead]
      ring
  | succ n =>
      simp only [fRecurrenceBackTerm]
      unfold f3Term f2Term fCatalystTerm
      have hpfactor : 1 - (A * q) * (q ^ 2) ^ (n + 1) ≠ 0 := by
        have hz := hp (n + 2)
        rw [show n + 2 = (n + 1) + 1 by omega,
          Upstream.finiteQPoch_succ] at hz
        exact right_ne_zero_of_mul hz
      have hbeq : 1 - (A * q) * (q ^ 2) ^ (n + 1) =
          1 - A * q ^ 3 * q ^ (2 * n) := by
        rw [← pow_mul]
        ring
      rw [hbeq] at hpfactor
      have hpfactor' : 1 - A * q ^ 3 * q ^ (n * 2) ≠ 0 := by
        simpa only [Nat.mul_comm] using hpfactor
      field_simp [hp (n + 1), hp (n + 2), he n, he (n + 1)]
      rw [show Upstream.finiteQPoch (A * q) (q ^ 2) (n + 2) =
          Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) *
            (1 - (A * q) * (q ^ 2) ^ (n + 1)) by
        convert Upstream.finiteQPoch_succ (A * q) (q ^ 2) (n + 1) using 1 <;> (try rfl) <;>
          omega,
        Upstream.finiteQPoch_succ q q n]
      rw [show (q ^ 2) ^ (n + 1) = q ^ (2 * n + 2) by
        rw [← pow_mul]
        congr 1]
      have hefactor : 1 - q * q ^ n ≠ 0 := by
        have hz := he (n + 1)
        rw [Upstream.finiteQPoch_succ] at hz
        exact right_ne_zero_of_mul hz
      field_simp [he n, hefactor]
      convert sub_eq_sub_mul_inv_add_mul_inv
        (A * A ^ n * q * q ^ (n * 2) * q ^ (n ^ 2) *
          (Upstream.finiteQPoch (A * q) (q ^ 2) (1 + n))⁻¹ *
          (Upstream.finiteQPoch q q n)⁻¹)
        (A * A ^ n * q ^ 2 * q ^ (n * 3) * q ^ (n ^ 2) *
          (Upstream.finiteQPoch (A * q) (q ^ 2) (1 + n))⁻¹ *
          (Upstream.finiteQPoch q q n)⁻¹)
        (A * q ^ 3 * q ^ (n * 2)) hpfactor' using 1 <;> ring

/-- The source's catalyst calculation, with every shift justified by
absolute convergence. -/
theorem fSeries_three_sub_two
    (A q : ℂ) (h : fRegularDomain A q) :
    f3Series A q - f2Series A q =
      (A ^ 2 * q ^ 4 / (1 - A * q)) *
        f1Series (A * q ^ 2) q := by
  have hshift := fRegularDomain_shift A q h
  have hfirst := fRecurrenceFirstTerm_summable A q h
  have hcatalyst := fCatalystTerm_summable A q h
  have hmiddle := fRecurrenceMiddleTerm_summable A q h
  have hthree := f3Term_summable A q h
  have htwo := f2Term_summable A q h
  have hone := f1Term_summable (A * q ^ 2) q hshift
  have hfirstTail : Summable (fun n : ℕ =>
      fRecurrenceFirstTerm A q (n + 1)) :=
    (summable_nat_add_iff 1).2 hfirst
  have hfirstSplit := hfirst.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, fRecurrenceFirstTerm_zero, zero_add] at hfirstSplit
  have hbackTail : Summable (fun n : ℕ =>
      fRecurrenceBackTerm A q (n + 1)) :=
    hmiddle.congr (fun n => (fRecurrenceBack_succ_eq_middle A q n).symm)
  have hback : Summable (fRecurrenceBackTerm A q) :=
    (summable_nat_add_iff 1).1 hbackTail
  have hbackSplit := hback.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hbackSplit
  change 0 + (∑' n : ℕ, fRecurrenceBackTerm A q (n + 1)) =
    ∑' n : ℕ, fRecurrenceBackTerm A q n at hbackSplit
  rw [zero_add] at hbackSplit
  have hdiff := hthree.sub htwo
  have hdiffCatalyst := hdiff.add hcatalyst
  have hidentity :
      (A ^ 2 * q ^ 4 / (1 - A * q)) * f1Series (A * q ^ 2) q +
          (∑' n : ℕ, fCatalystTerm A q n) =
        (f3Series A q - f2Series A q) +
          ∑' n : ℕ, fCatalystTerm A q n := by
    unfold f1Series f2Series f3Series
    calc
      (A ^ 2 * q ^ 4 / (1 - A * q)) *
            (∑' n : ℕ, f1Term (A * q ^ 2) q n) +
          ∑' n : ℕ, fCatalystTerm A q n =
        (∑' n : ℕ, (A ^ 2 * q ^ 4 / (1 - A * q)) *
            f1Term (A * q ^ 2) q n) +
          ∑' n : ℕ, fCatalystTerm A q n := by rw [tsum_mul_left]
      _ = (∑' n : ℕ, fRecurrenceFirstTerm A q (n + 1)) +
          ∑' n : ℕ, fCatalystTerm A q n := by
        congr 1
        exact tsum_congr (fun n =>
          (fRecurrenceFirst_succ_eq_scaled_f1Term A q h n).symm)
      _ = (∑' n : ℕ, fRecurrenceFirstTerm A q n) +
          ∑' n : ℕ, fCatalystTerm A q n := by rw [hfirstSplit]
      _ = ∑' n : ℕ, (fRecurrenceFirstTerm A q n +
          fCatalystTerm A q n) := (hfirst.tsum_add hcatalyst).symm
      _ = ∑' n : ℕ, fRecurrenceMiddleTerm A q n :=
        tsum_congr (fRecurrenceFirst_add_catalyst A q)
      _ = ∑' n : ℕ, fRecurrenceBackTerm A q (n + 1) :=
        tsum_congr (fun n => (fRecurrenceBack_succ_eq_middle A q n).symm)
      _ = ∑' n : ℕ, fRecurrenceBackTerm A q n := hbackSplit
      _ = ∑' n : ℕ, ((f3Term A q n - f2Term A q n) +
          fCatalystTerm A q n) :=
        tsum_congr (fRecurrenceBack_eq_difference_add_catalyst A q h)
      _ = (∑' n : ℕ, (f3Term A q n - f2Term A q n)) +
          ∑' n : ℕ, fCatalystTerm A q n :=
        hdiff.tsum_add hcatalyst
      _ = ((∑' n : ℕ, f3Term A q n) - ∑' n : ℕ, f2Term A q n) +
          ∑' n : ℕ, fCatalystTerm A q n := by rw [hthree.tsum_sub htwo]
  exact (add_right_cancel hidentity).symm

theorem f1Term_eq_inv_mul_f3Term_shift
    (A q : ℂ) (h : fRegularDomain A q) (n : ℕ) :
    f1Term A q n = (1 - A * q)⁻¹ * f3Term (A * q ^ 2) q n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hp (m : ℕ) : Upstream.finiteQPoch (A * q) (q ^ 2) m ≠ 0 :=
    finiteQPoch_ne_zero_of_infinity439 (A * q) (q ^ 2) hq2 h.2 m
  have hhead : 1 - A * q ≠ 0 := by
    have hz := hp 1
    simpa [Upstream.finiteQPoch] using hz
  have hprefix :
      (1 - A * q) * Upstream.finiteQPoch (A * q ^ 3) (q ^ 2) n =
        Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) := by
    have hs := finiteQPoch_parameter_shift (A * q) (q ^ 2) n
    have hsucc :
        Upstream.finiteQPoch (A * q) (q ^ 2) (n + 1) =
          Upstream.finiteQPoch (A * q) (q ^ 2) n *
            (1 - (A * q) * (q ^ 2) ^ n) :=
      Upstream.finiteQPoch_succ (A * q) (q ^ 2) n
    calc
      _ = (1 - (A * q) * (q ^ 2) ^ n) *
          Upstream.finiteQPoch (A * q) (q ^ 2) n := by
            convert hs using 1 <;> (try rfl) <;> ring
      _ = _ := by rw [hsucc]; ring
  unfold f1Term f3Term
  rw [show (A * q ^ 2) * q = A * q ^ 3 by ring, ← hprefix]
  rw [show (A * q ^ 2) ^ n * q ^ (n ^ 2) =
      A ^ n * q ^ (n ^ 2 + 2 * n) by
    rw [mul_pow, ← pow_mul, pow_add]
    ring]
  field_simp [hhead]

theorem f1Series_eq_inv_mul_f3Series_shift
    (A q : ℂ) (h : fRegularDomain A q) :
    f1Series A q = (1 - A * q)⁻¹ * f3Series (A * q ^ 2) q := by
  unfold f1Series f3Series
  calc
    (∑' n : ℕ, f1Term A q n) =
        ∑' n : ℕ, (1 - A * q)⁻¹ * f3Term (A * q ^ 2) q n :=
      tsum_congr (f1Term_eq_inv_mul_f3Term_shift A q h)
    _ = _ := by rw [tsum_mul_left]

theorem fSeries_three_sub_two_shifted
    (A q : ℂ) (h : fRegularDomain A q) :
    f3Series A q - f2Series A q =
      A ^ 2 * q ^ 4 * (1 - A * q)⁻¹ * (1 - A * q ^ 3)⁻¹ *
        f3Series (A * q ^ 4) q := by
  rw [fSeries_three_sub_two A q h,
    f1Series_eq_inv_mul_f3Series_shift (A * q ^ 2) q
      (fRegularDomain_shift A q h)]
  ring_nf

/-- The direct `Q_{2,3,i}` numerator, before division by `(A*q;q)_∞`. -/
noncomputable def qTerm (i : ℕ) (A q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * A ^ (3 * n) *
      q ^ (7 * n ^ 2 + (7 - 2 * i) * n) *
      (1 - A ^ i * q ^ ((2 * n + 1) * (2 * i))) *
      Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

noncomputable def qSeries (i : ℕ) (A q : ℂ) : ℂ :=
  ∑' n : ℕ, qTerm i A q n

/-- Entry 4.3.1 uses the equivalent `Q_{2,3,3}` numerator in polynomial
very-well-poised form. -/
noncomputable def q3AltTerm (A q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * A ^ (3 * n) * q ^ (7 * n ^ 2 - n) *
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
        A (q ^ 2) n /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

noncomputable def q3AltSeries (A q : ℂ) : ℂ :=
  ∑' n : ℕ, q3AltTerm A q n

/-! ## Absolute convergence -/

/-- The direct `Q` numerator is absolutely summable throughout the open
unit disk.  The estimate is uniform in the index `i`; its only relevant
decay is the factor `q^(7*n^2)`. -/
theorem qTerm_summable (i : ℕ) (A q : ℂ) (hq : ‖q‖ < 1) :
    Summable (qTerm i A q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  let P : ℝ := 1 + ‖A‖ * ‖q ^ 2‖
  let K : ℝ := ‖A‖ ^ 3 * P
  let D : ℝ := (1 + ‖A‖ ^ i) * Cq
  have hK0 : 0 ≤ K := by dsimp [K, P]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hfinite := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
    (q ^ 2) (q ^ 2) A ‖A‖ hq2 (norm_nonneg A) le_rfl n
  have hfinite' :
      ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n‖ ≤ P ^ n := by
    simpa [P] using hfinite
  have hfactor :
      ‖1 - A ^ i * q ^ ((2 * n + 1) * (2 * i))‖ ≤ 1 + ‖A‖ ^ i := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖A ^ i * q ^ ((2 * n + 1) * (2 * i))‖ :=
        norm_sub_le _ _
      _ ≤ 1 + ‖A‖ ^ i := by
        rw [norm_one, norm_mul, norm_pow, norm_pow]
        have hp : ‖q‖ ^ ((2 * n + 1) * (2 * i)) ≤ 1 :=
          pow_le_one₀ (norm_nonneg q) hq.le
        have hm :=
          mul_le_mul_of_nonneg_left hp (pow_nonneg (norm_nonneg A) i)
        nlinarith
  have hA : ‖A‖ ^ (3 * n) = (‖A‖ ^ 3) ^ n := by
    rw [← pow_mul]
  have hexp : n ^ 2 ≤ 7 * n ^ 2 + (7 - 2 * i) * n := by omega
  have hweight :
      ‖q‖ ^ (7 * n ^ 2 + (7 - 2 * i) * n) ≤ ‖q‖ ^ (n ^ 2) :=
    by exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  unfold qTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow]
  have hcore :
      ‖A‖ ^ (3 * n) *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n‖ ≤ K ^ n := by
    calc
      _ ≤ (‖A‖ ^ 3) ^ n * P ^ n := by rw [hA]; gcongr
      _ = K ^ n := by dsimp [K]; rw [mul_pow]
  have h1 :
      ((1 * ‖A‖ ^ (3 * n)) *
          ‖q‖ ^ (7 * n ^ 2 + (7 - 2 * i) * n)) *
          ‖1 - A ^ i * q ^ ((2 * n + 1) * (2 * i))‖ *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n‖ ≤
        K ^ n * ‖q‖ ^ (n ^ 2) * (1 + ‖A‖ ^ i) := by
    calc
      _ = (‖A‖ ^ (3 * n) *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n‖) *
          ‖q‖ ^ (7 * n ^ 2 + (7 - 2 * i) * n) *
          ‖1 - A ^ i * q ^ ((2 * n + 1) * (2 * i))‖ := by ring
      _ ≤ K ^ n * ‖q‖ ^ (n ^ 2) * (1 + ‖A‖ ^ i) := by gcongr
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
  have h2 := mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
  convert h2 using 1 <;> (try rfl) <;> dsimp [D] <;> ring

/-- Absolute convergence of the polynomial form of `Q_3`. -/
theorem q3AltTerm_summable (A q : ℂ) (hq : ‖q‖ < 1) :
    Summable (q3AltTerm A q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Cv, hCv0, hCv⟩ :=
    Entry_4_2_16.exists_vwpContinuation_norm_bound A (q ^ 2) hq2
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  let K : ℝ := ‖A‖ ^ 3
  let D : ℝ := Cv * Cq
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hexp : n ^ 2 ≤ 7 * n ^ 2 - n := by
    apply Nat.le_sub_of_add_le
    cases n with
    | zero => norm_num
    | succ n =>
        have hs : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
        nlinarith
  have hweight : ‖q‖ ^ (7 * n ^ 2 - n) ≤ ‖q‖ ^ (n ^ 2) :=
    by exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  unfold q3AltTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow]
  have hA : ‖A‖ ^ (3 * n) = K ^ n := by
    dsimp [K]
    rw [← pow_mul]
  have h1 :
      ((1 * ‖A‖ ^ (3 * n)) * ‖q‖ ^ (7 * n ^ 2 - n)) *
          ‖Chapter03.Entry_3_6_6.Watson.vwpContinuation A (q ^ 2) n‖ ≤
        K ^ n * ‖q‖ ^ (n ^ 2) * Cv := by
    rw [hA]
    calc
      ((1 * K ^ n) * ‖q‖ ^ (7 * n ^ 2 - n)) *
          ‖Chapter03.Entry_3_6_6.Watson.vwpContinuation A (q ^ 2) n‖ ≤
        ((1 * K ^ n) * ‖q‖ ^ (7 * n ^ 2 - n)) * Cv :=
          mul_le_mul_of_nonneg_left (hCv n)
            (mul_nonneg (by positivity) (by positivity))
      _ ≤ K ^ n * ‖q‖ ^ (n ^ 2) * Cv := by
        have hw := mul_le_mul_of_nonneg_left hweight (pow_nonneg hK0 n)
        exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hw) hCv0
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
  have h2 := mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
  convert h2 using 1 <;> (try rfl) <;> dsimp [D] <;> ring

/-! ## Sills' polynomial `Q_3` lemma -/

/-- The first summand after splitting
`1-A*q^(4*n)=q^(2*n)*(1-A*q^(2*n))+(1-q^(2*n))`. -/
noncomputable def q3LemmaFirstTerm (A q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * A ^ (3 * n) * q ^ (7 * n ^ 2 + n) *
      Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The second summand in Sills' split, already cancelled and written so
that its zeroth term is visibly zero. -/
noncomputable def q3LemmaSecondTerm (A q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
      (-1 : ℂ) ^ (n + 1) * A ^ (3 * (n + 1)) *
        q ^ (7 * (n + 1) ^ 2 - (n + 1)) *
        Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n /
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

theorem q3AltTerm_eq_lemmaPieces
    (A q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    q3AltTerm A q n =
      q3LemmaFirstTerm A q n + q3LemmaSecondTerm A q n := by
  cases n with
  | zero =>
      simp [q3AltTerm, q3LemmaFirstTerm, q3LemmaSecondTerm,
        Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  | succ n =>
      let m : ℕ := n + 1
      have hm : m = n + 1 := rfl
      have hmpos : 1 ≤ m := by dsimp [m]; omega
      have hq2 : ‖q ^ 2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
      have hfactor : 1 - q ^ 2 * (q ^ 2) ^ n ≠ 0 := by
        have hs := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (n + 1)
        rw [Upstream.finiteQPoch_succ] at hs
        exact right_ne_zero_of_mul hs
      have hbase : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * m) := by
        rw [← pow_mul, hm, show 2 * (n + 1) = 2 + 2 * n by omega,
          pow_add]
      have hdouble : (q ^ 2) ^ (2 * m) = q ^ (4 * m) := by
        rw [← pow_mul]
        congr 1
        omega
      have hexp : 7 * m ^ 2 + m = (7 * m ^ 2 - m) + 2 * m := by
        have hle : m ≤ 7 * m ^ 2 := by nlinarith
        omega
      have hpow : q ^ (7 * m ^ 2 + m) =
          q ^ (7 * m ^ 2 - m) * q ^ (2 * m) := by
        rw [hexp, pow_add]
      subst m
      change q3AltTerm A q (n + 1) =
        q3LemmaFirstTerm A q (n + 1) + q3LemmaSecondTerm A q (n + 1)
      unfold q3AltTerm q3LemmaFirstTerm
        Chapter03.Entry_3_6_6.Watson.vwpContinuation
      simp only [q3LemmaSecondTerm]
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      field_simp [hEuler, hfactor]
      rw [hbase, hdouble, hpow]
      ring

/-- The first piece has the same square decay as every direct `Q` term. -/
theorem q3LemmaFirstTerm_summable (A q : ℂ) (hq : ‖q‖ < 1) :
    Summable (q3LemmaFirstTerm A q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  let P : ℝ := 1 + ‖A‖ * ‖q ^ 2‖
  let K : ℝ := ‖A‖ ^ 3 * P
  have hK0 : 0 ≤ K := by dsimp [K, P]; positivity
  have hmajor : Summable (fun n : ℕ =>
      Cq * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left Cq
  apply hmajor.of_norm_bounded
  intro n
  have hfinite := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
    (q ^ 2) (q ^ 2) A ‖A‖ hq2 (norm_nonneg A) le_rfl n
  have hfinite' :
      ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n‖ ≤ P ^ n := by
    simpa [P] using hfinite
  have hA : ‖A‖ ^ (3 * n) = (‖A‖ ^ 3) ^ n := by rw [← pow_mul]
  have hexp : n ^ 2 ≤ 7 * n ^ 2 + n := by omega
  have hweight : ‖q‖ ^ (7 * n ^ 2 + n) ≤ ‖q‖ ^ (n ^ 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  unfold q3LemmaFirstTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow]
  have hcore :
      ‖A‖ ^ (3 * n) *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n‖ ≤ K ^ n := by
    calc
      _ ≤ (‖A‖ ^ 3) ^ n * P ^ n := by rw [hA]; gcongr
      _ = K ^ n := by dsimp [K]; rw [mul_pow]
  have h1 :
      ((1 * ‖A‖ ^ (3 * n)) * ‖q‖ ^ (7 * n ^ 2 + n)) *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n‖ ≤
        K ^ n * ‖q‖ ^ (n ^ 2) := by
    calc
      _ = (‖A‖ ^ (3 * n) *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n‖) *
          ‖q‖ ^ (7 * n ^ 2 + n) := by ring
      _ ≤ _ := mul_le_mul hcore hweight (by positivity) (by positivity)
  have h2 := mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
  convert h2 using 1 <;> (try rfl) <;> ring

theorem q3LemmaSecondTerm_summable (A q : ℂ) (hq : ‖q‖ < 1) :
    Summable (q3LemmaSecondTerm A q) := by
  have hsum : Summable (fun n : ℕ =>
      q3LemmaFirstTerm A q n + q3LemmaSecondTerm A q n) :=
    (q3AltTerm_summable A q hq).congr
      (fun n => q3AltTerm_eq_lemmaPieces A q hq n)
  have h := hsum.sub (q3LemmaFirstTerm_summable A q hq)
  simpa only [add_sub_cancel_left] using h

theorem q3LemmaFirst_add_second_succ
    (A q : ℂ) (n : ℕ) :
    q3LemmaFirstTerm A q n + q3LemmaSecondTerm A q (n + 1) =
      qTerm 3 A q n := by
  unfold q3LemmaFirstTerm q3LemmaSecondTerm qTerm
  norm_num
  have hsign : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
    rw [pow_succ]
    ring
  have hA : A ^ (3 * (n + 1)) = A ^ (3 * n) * A ^ 3 := by
    rw [show 3 * (n + 1) = 3 * n + 3 by omega, pow_add]
  have hsource : (2 * n + 1) * 6 = 12 * n + 6 := by omega
  have hshift : 7 * (n + 1) ^ 2 - (n + 1) =
      (7 * n ^ 2 + n) + (12 * n + 6) := by
    have hle : n + 1 ≤ 7 * (n + 1) ^ 2 := by nlinarith
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [hsq] at hle ⊢
    omega
  rw [hsign, hA, hsource, hshift, pow_add]
  ring

/-- Sills' Lemma `Qdkk` in numerator form: the polynomial expression
reused from Entry 4.3.1 equals the direct `Q_{2,3,3}` series. -/
theorem q3AltSeries_eq_qSeries_three
    (A q : ℂ) (hq : ‖q‖ < 1) :
    q3AltSeries A q = qSeries 3 A q := by
  have hfirst := q3LemmaFirstTerm_summable A q hq
  have hsecond := q3LemmaSecondTerm_summable A q hq
  have htail : Summable (fun n : ℕ => q3LemmaSecondTerm A q (n + 1)) :=
    (summable_nat_add_iff 1).2 hsecond
  have hsplit := hsecond.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  have hzero : q3LemmaSecondTerm A q 0 = 0 := rfl
  rw [hzero, zero_add] at hsplit
  unfold q3AltSeries qSeries
  calc
    (∑' n : ℕ, q3AltTerm A q n) =
        ∑' n : ℕ, (q3LemmaFirstTerm A q n +
          q3LemmaSecondTerm A q n) :=
      tsum_congr (q3AltTerm_eq_lemmaPieces A q hq)
    _ = (∑' n : ℕ, q3LemmaFirstTerm A q n) +
        ∑' n : ℕ, q3LemmaSecondTerm A q n := hfirst.tsum_add hsecond
    _ = (∑' n : ℕ, q3LemmaFirstTerm A q n) +
        ∑' n : ℕ, q3LemmaSecondTerm A q (n + 1) := by
      exact congrArg (fun z => (∑' n : ℕ, q3LemmaFirstTerm A q n) + z)
        hsplit.symm
    _ = ∑' n : ℕ, (q3LemmaFirstTerm A q n +
        q3LemmaSecondTerm A q (n + 1)) := (hfirst.tsum_add htail).symm
    _ = ∑' n : ℕ, qTerm 3 A q n :=
      tsum_congr (q3LemmaFirst_add_second_succ A q)

/-! ## Reuse of the Entry 4.3.1 Bailey theorem -/

private theorem triangular_double439 (n : ℕ) :
    RNotesQseries.triangular (2 * n) = n * (2 * n + 1) := by
  unfold RNotesQseries.triangular
  rw [show 2 * n * (2 * n + 1) =
      2 * (n * (2 * n + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

private theorem entry439_alt_exponent (n : ℕ) :
    2 * n + 7 * n ^ 2 = 3 * n + (7 * n ^ 2 - n) := by
  cases n with
  | zero => norm_num
  | succ n =>
      have hle : n + 1 ≤ 7 * (n + 1) ^ 2 := by nlinarith
      omega

@[simp] private theorem qPochhammerInfinity_zero_parameter439 (q : ℂ) :
    qPochhammerInfinity 0 q = 1 := by
  simp [qPochhammerInfinity, qPochhammerFactor]

theorem entry431LeftTerm_zero_eq_f3Term
    (x q : ℂ) (n : ℕ) :
    Entry_4_3_1.leftTerm x 0 q n = f3Term (x * q) q n := by
  unfold Entry_4_3_1.leftTerm f3Term
  rw [Entry_4_3_1.H_zero_b]
  rw [mul_pow]
  congr 1
  · have htri := RNotesQseries.two_mul_triangular n
    have hexp :
        RNotesQseries.triangular n +
            RNotesQseries.triangular n = n ^ 2 + n := by
      calc
        _ = 2 * RNotesQseries.triangular n := by omega
        _ = n * (n + 1) := htri
        _ = n ^ 2 + n := by ring
    calc
      x ^ n * q ^ RNotesQseries.triangular n *
            q ^ RNotesQseries.triangular n =
          x ^ n * q ^
            (RNotesQseries.triangular n +
              RNotesQseries.triangular n) := by
                rw [pow_add]
                ring
      _ = x ^ n * q ^ (n ^ 2 + n) := by
        rw [hexp]
      _ = x ^ n * q ^ n * q ^ (n ^ 2) := by rw [pow_add]; ring
  · ring

theorem entry431LeftSeries_zero_eq_f3Series (x q : ℂ) :
    Entry_4_3_1.leftSeries x 0 q = f3Series (x * q) q := by
  unfold Entry_4_3_1.leftSeries f3Series
  exact tsum_congr (entry431LeftTerm_zero_eq_f3Term x q)

theorem entry431RightTerm_zero_eq_q3AltTerm
    (x q : ℂ) (n : ℕ) :
    Entry_4_3_1.correctedRightTerm x 0 q n =
      q3AltTerm (x * q) q n := by
  unfold Entry_4_3_1.correctedRightTerm q3AltTerm
    Entry_4_3_1.rightTail Entry_4_3_1.sourceExponent
  rw [Entry_4_3_1.H_zero_b]
  simp only [zero_mul, neg_zero]
  rw [qPochhammerInfinity_zero_parameter439]
  simp only [mul_one, mul_pow]
  rw [triangular_double439]
  have hqpow :
      q ^ (2 * n) * q ^ (7 * n ^ 2) =
        q ^ (3 * n) * q ^ (7 * n ^ 2 - n) := by
    rw [← pow_add, ← pow_add, entry439_alt_exponent]
  have hxpow : x ^ (2 * n) * x ^ n = x ^ (3 * n) := by
    rw [← pow_add]
    congr 1
    omega
  have hleftq :
      q ^ (n * (2 * n + 1)) * q ^ (5 * n ^ 2 + n) =
        q ^ (2 * n) * q ^ (7 * n ^ 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  calc
    _ = (-1 : ℂ) ^ n *
        Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (x * q) (q ^ 2) n *
        (x ^ (2 * n) * x ^ n) *
        (q ^ (n * (2 * n + 1)) * q ^ (5 * n ^ 2 + n)) /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by ring
    _ = (-1 : ℂ) ^ n *
        Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (x * q) (q ^ 2) n *
        x ^ (3 * n) *
        (q ^ (3 * n) * q ^ (7 * n ^ 2 - n)) /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
          rw [hxpow, hleftq, hqpow]
    _ = _ := by ring

theorem entry431RightSeries_zero_eq_q3AltSeries (x q : ℂ) :
    Entry_4_3_1.correctedRightSeries x 0 q =
      q3AltSeries (x * q) q := by
  unfold Entry_4_3_1.correctedRightSeries q3AltSeries
  exact tsum_congr (entry431RightTerm_zero_eq_q3AltTerm x q)

/-- The already formalized Entry 4.3.1 identity is exactly the
`F_{2,3,3}=Q_{2,3,3}` seed after writing `A=x*q`. -/
theorem f3_eq_q3Alt_of_entry431
    (x q : ℂ)
    (hdom : Entry_4_3_1.correctedDomain x 0 q) :
    qPochhammerInfinity (x * q ^ 2) q * f3Series (x * q) q =
      q3AltSeries (x * q) q := by
  have h := Entry_4_3_1.identity x 0 q hdom
  unfold Entry_4_3_1.correctedStatement at h
  rwa [entry431LeftSeries_zero_eq_f3Series,
    entry431RightSeries_zero_eq_q3AltSeries] at h

/-! ## The `Q_3-Q_2` contiguous relation -/

theorem qTerm_one_explicit (A q : ℂ) (n : ℕ) :
    qTerm 1 A q n =
      (-1 : ℂ) ^ n * A ^ (3 * n) * q ^ (7 * n ^ 2 + 5 * n) *
        (1 - A * q ^ ((2 * n + 1) * 2)) *
        Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  unfold qTerm
  norm_num

/-- The part of `Q_3-Q_2` carrying `1-q^(2*n)`. -/
noncomputable def qDifferenceFirstTerm (A q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * A ^ (3 * n) * q ^ (7 * n ^ 2 + n) *
      (1 - q ^ (2 * n)) *
      Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The part of `Q_3-Q_2` carrying the next parameter factor. -/
noncomputable def qDifferenceSecondTerm (A q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * A ^ (3 * n + 2) *
      q ^ (7 * n ^ 2 + 11 * n + 4) *
      Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1) /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

theorem qTerm_three_sub_two (A q : ℂ) (n : ℕ) :
    qTerm 3 A q n - qTerm 2 A q n =
      qDifferenceFirstTerm A q n + qDifferenceSecondTerm A q n := by
  unfold qTerm qDifferenceFirstTerm qDifferenceSecondTerm
  norm_num
  ring_nf

/-- Absolute convergence of the second shifted piece in `Q_3-Q_2`. -/
theorem qDifferenceSecondTerm_summable (A q : ℂ) (hq : ‖q‖ < 1) :
    Summable (qDifferenceSecondTerm A q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  let P : ℝ := 1 + ‖A‖ * ‖q ^ 2‖
  let K : ℝ := ‖A‖ ^ 3 * P
  let D : ℝ := ‖A‖ ^ 2 * P * Cq
  have hK0 : 0 ≤ K := by dsimp [K, P]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hfinite := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
    (q ^ 2) (q ^ 2) A ‖A‖ hq2 (norm_nonneg A) le_rfl (n + 1)
  have hfinite' :
      ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1)‖ ≤
        P ^ n * P := by
    calc
      _ ≤ P ^ (n + 1) := by simpa [P] using hfinite
      _ = P ^ n * P := by rw [pow_succ]
  have hA : ‖A‖ ^ (3 * n + 2) = (‖A‖ ^ 3) ^ n * ‖A‖ ^ 2 := by
    rw [show 3 * n + 2 = 3 * n + 2 by rfl, pow_add, ← pow_mul]
  have hexp : n ^ 2 ≤ 7 * n ^ 2 + 11 * n + 4 := by omega
  have hweight :
      ‖q‖ ^ (7 * n ^ 2 + 11 * n + 4) ≤ ‖q‖ ^ (n ^ 2) :=
    by exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  unfold qDifferenceSecondTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow]
  have hcore :
      ‖A‖ ^ (3 * n + 2) *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1)‖ ≤
        K ^ n * (‖A‖ ^ 2 * P) := by
    calc
      _ ≤ ((‖A‖ ^ 3) ^ n * ‖A‖ ^ 2) * (P ^ n * P) := by
        rw [hA]
        gcongr
      _ = K ^ n * (‖A‖ ^ 2 * P) := by
        dsimp [K]
        rw [mul_pow]
        ring
  have h1 :
      ((1 * ‖A‖ ^ (3 * n + 2)) *
          ‖q‖ ^ (7 * n ^ 2 + 11 * n + 4)) *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1)‖ ≤
        K ^ n * ‖q‖ ^ (n ^ 2) * (‖A‖ ^ 2 * P) := by
    calc
      _ = (‖A‖ ^ (3 * n + 2) *
          ‖Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1)‖) *
          ‖q‖ ^ (7 * n ^ 2 + 11 * n + 4) := by ring
      _ ≤ (K ^ n * (‖A‖ ^ 2 * P)) * ‖q‖ ^ (n ^ 2) :=
        mul_le_mul hcore hweight (by positivity) (by positivity)
      _ = K ^ n * ‖q‖ ^ (n ^ 2) * (‖A‖ ^ 2 * P) := by ring
  have h2 := mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
  convert h2 using 1 <;> (try rfl) <;> dsimp [D] <;> ring

/-- Absolute convergence of the first shifted piece in `Q_3-Q_2`. -/
theorem qDifferenceFirstTerm_summable (A q : ℂ) (hq : ‖q‖ < 1) :
    Summable (qDifferenceFirstTerm A q) := by
  have hdiff := (qTerm_summable 3 A q hq).sub (qTerm_summable 2 A q hq)
  have hsum : Summable (fun n : ℕ =>
      qDifferenceFirstTerm A q n + qDifferenceSecondTerm A q n) :=
    hdiff.congr (fun n => qTerm_three_sub_two A q n)
  have h := hsum.sub (qDifferenceSecondTerm_summable A q hq)
  simpa only [add_sub_cancel_right] using h

@[simp] theorem qDifferenceFirstTerm_zero (A q : ℂ) :
    qDifferenceFirstTerm A q 0 = 0 := by
  simp [qDifferenceFirstTerm]

/-- After shifting the first part, the two pieces combine into the
`Q_1(A*q^2)` summand. -/
theorem qDifferenceFirst_succ_add_second
    (A q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qDifferenceFirstTerm A q (n + 1) +
        qDifferenceSecondTerm A q n =
      A ^ 2 * q ^ 4 * (1 - A * q ^ 2) *
        qTerm 1 (A * q ^ 2) q n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hEulerSucc := finiteEulerPochhammer_ne_zero
    (q ^ 2) hq2 (n + 1)
  have hEulerFactor : 1 - q ^ 2 * (q ^ 2) ^ n ≠ 0 := by
    rw [Upstream.finiteQPoch_succ] at hEulerSucc
    exact right_ne_zero_of_mul hEulerSucc
  have hshift := finiteQPoch_parameter_shift
    (A * q ^ 2) (q ^ 2) n
  have hparameter : (A * q ^ 2) * q ^ 2 = A * q ^ 4 := by ring
  rw [hparameter] at hshift
  have hprefix :
      (1 - A * q ^ 2) *
          Upstream.finiteQPoch (A * q ^ 4) (q ^ 2) n =
        Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1) := by
    calc
      _ = (1 - A * q ^ 2 * (q ^ 2) ^ n) *
          Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n := hshift
      _ = _ := by rw [Upstream.finiteQPoch_succ]; ring
  have hfirst :
      qDifferenceFirstTerm A q (n + 1) =
        -((-1 : ℂ) ^ n * A ^ (3 * n + 3) *
          q ^ (7 * n ^ 2 + 15 * n + 8) *
          Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1) /
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) := by
    unfold qDifferenceFirstTerm
    rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
    have hsign : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
      rw [pow_succ]
      ring
    have hAexp : 3 * (n + 1) = 3 * n + 3 := by omega
    have hqexp : 7 * (n + 1) ^ 2 + (n + 1) =
        7 * n ^ 2 + 15 * n + 8 := by ring
    have hfactor : q ^ (2 * (n + 1)) =
        q ^ 2 * (q ^ 2) ^ n := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega,
        pow_add, ← pow_mul]
    rw [hsign, hAexp, hqexp, hfactor]
    field_simp [hEuler, hEulerFactor]
  rw [hfirst]
  unfold qDifferenceSecondTerm
  rw [qTerm_one_explicit]
  rw [show (A * q ^ 2) * q ^ 2 = A * q ^ 4 by ring]
  have hApow : (A * q ^ 2) ^ (3 * n) =
      A ^ (3 * n) * q ^ (6 * n) := by
    rw [mul_pow, ← pow_mul]
    congr 2
    omega
  rw [hApow]
  have hqexp : 6 * n + (7 * n ^ 2 + 5 * n) =
      7 * n ^ 2 + 11 * n := by ring
  have hqcombine :
      q ^ (6 * n) * q ^ (7 * n ^ 2 + 5 * n) =
        q ^ (7 * n ^ 2 + 11 * n) := by
    rw [← pow_add, hqexp]
  have hfactor :
      A * q ^ 2 * q ^ ((2 * n + 1) * 2) =
        A * q ^ (4 * n + 4) := by
    rw [show (2 * n + 1) * 2 = 4 * n + 2 by ring,
      show 4 * n + 4 = 2 + (4 * n + 2) by omega, pow_add]
    ring
  have hAcombine : A ^ 2 * A ^ (3 * n) = A ^ (3 * n + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hqscale : q ^ 4 * q ^ (7 * n ^ 2 + 11 * n) =
      q ^ (7 * n ^ 2 + 11 * n + 4) := by
    rw [← pow_add]
    congr 1
    omega
  have hscaledCore :
      A ^ 2 * q ^ 4 *
          ((A ^ (3 * n) * q ^ (6 * n)) *
            q ^ (7 * n ^ 2 + 5 * n)) =
        A ^ (3 * n + 2) * q ^ (7 * n ^ 2 + 11 * n + 4) := by
    calc
      _ = (A ^ 2 * A ^ (3 * n)) *
          (q ^ 4 * (q ^ (6 * n) * q ^ (7 * n ^ 2 + 5 * n))) := by ring
      _ = A ^ (3 * n + 2) *
          (q ^ 4 * q ^ (7 * n ^ 2 + 11 * n)) := by
            rw [hAcombine, hqcombine]
      _ = _ := by rw [hqscale]
  have hfirstA : A ^ (3 * n + 3) = A ^ (3 * n + 2) * A := by
    rw [show 3 * n + 3 = (3 * n + 2) + 1 by omega, pow_succ]
  have hfirstq : q ^ (7 * n ^ 2 + 15 * n + 8) =
      q ^ (7 * n ^ 2 + 11 * n + 4) * q ^ (4 * n + 4) := by
    have he : 7 * n ^ 2 + 15 * n + 8 =
        (7 * n ^ 2 + 11 * n + 4) + (4 * n + 4) := by ring
    rw [he, pow_add]
  rw [hfactor]
  field_simp [hEuler]
  calc
    _ = A ^ (3 * n + 2) *
        q ^ (7 * n ^ 2 + 11 * n + 4) *
        (1 - A * q ^ (4 * n + 4)) *
        Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1) := by
          rw [hfirstA, hfirstq]
          ring
    _ = A ^ (3 * n + 2) *
        q ^ (7 * n ^ 2 + 11 * n + 4) *
        (1 - A * q ^ (4 * n + 4)) *
        ((1 - A * q ^ 2) *
          Upstream.finiteQPoch (A * q ^ 4) (q ^ 2) n) := by rw [hprefix]
    _ = (A ^ 2 * q ^ 4 *
          ((A ^ (3 * n) * q ^ (6 * n)) *
            q ^ (7 * n ^ 2 + 5 * n))) *
        (1 - A * q ^ 2) *
        ((1 - A * q ^ (4 * n + 4)) *
          Upstream.finiteQPoch (A * q ^ 4) (q ^ 2) n) := by
            rw [hscaledCore]
            ring
    _ = _ := by ring

/-- The direct `Q_1` numerator is the shifted very-well-poised `Q_3`
numerator, including its leading finite factor. -/
theorem qTerm_one_eq_one_sub_mul_q3Alt
    (A q : ℂ) (n : ℕ) :
    qTerm 1 A q n =
      (1 - A * q ^ 2) * q3AltTerm (A * q ^ 2) q n := by
  rw [qTerm_one_explicit]
  unfold q3AltTerm
  rw [show (A * q ^ 2) ^ (3 * n) =
      A ^ (3 * n) * q ^ (6 * n) by
        rw [mul_pow, ← pow_mul]
        congr 2
        omega]
  have hexp : 6 * n + (7 * n ^ 2 - n) = 7 * n ^ 2 + 5 * n := by
    cases n with
    | zero => norm_num
    | succ n =>
        have hle : n + 1 ≤ 7 * (n + 1) ^ 2 := by nlinarith
        omega
  have hqpow :
      q ^ (6 * n) * q ^ (7 * n ^ 2 - n) =
        q ^ (7 * n ^ 2 + 5 * n) := by
    rw [← pow_add, hexp]
  by_cases hA : 1 - A * q ^ 2 = 0
  · have hparam : A * q ^ 2 = 1 := by
      exact (sub_eq_zero.mp hA).symm
    rw [hA, zero_mul]
    cases n with
    | zero => simpa using hA
    | succ n =>
        have hp :
            Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) (n + 1) = 0 := by
          rw [hparam]
          have hs := finiteQPoch_parameter_shift (1 : ℂ) (q ^ 2) n
          calc
            Upstream.finiteQPoch 1 (q ^ 2) (n + 1) =
                Upstream.finiteQPoch 1 (q ^ 2) n *
                  (1 - (q ^ 2) ^ n) := by
                    rw [Upstream.finiteQPoch_succ]
                    ring
            _ = (1 - (q ^ 2) ^ n) *
                Upstream.finiteQPoch 1 (q ^ 2) n := by ring
            _ = 0 := by
              have hz : (1 - (q ^ 2) ^ n) *
                  Upstream.finiteQPoch 1 (q ^ 2) n = 0 := by
                simpa using hs.symm
              exact hz
        rw [hp]
        ring
  · rw [Chapter03.Entry_3_6_6.Watson.vwpContinuation_eq_standard
      (A * q ^ 2) (q ^ 2) hA n]
    have hfactor :
        A * q ^ 2 * (q ^ 2) ^ (2 * n) =
          A * q ^ ((2 * n + 1) * 2) := by
      rw [← pow_mul,
        show (2 * n + 1) * 2 = 2 + 2 * (2 * n) by ring,
        pow_add]
      ring
    have hcancel :
        (1 - A * q ^ 2) *
            ((1 - A * q ^ 2 * (q ^ 2) ^ (2 * n)) /
              (1 - A * q ^ 2) *
              Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n) =
          (1 - A * q ^ 2 * (q ^ 2) ^ (2 * n)) *
            Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n := by
      field_simp [hA]
    rw [show
      (1 - A * q ^ 2) *
          ((-1 : ℂ) ^ n * (A ^ (3 * n) * q ^ (6 * n)) *
            q ^ (7 * n ^ 2 - n) *
            ((1 - A * q ^ 2 * (q ^ 2) ^ (2 * n)) /
              (1 - A * q ^ 2) *
              Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n) /
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) =
        (-1 : ℂ) ^ n * (A ^ (3 * n) * q ^ (6 * n)) *
          q ^ (7 * n ^ 2 - n) *
          ((1 - A * q ^ 2 * (q ^ 2) ^ (2 * n)) *
            Upstream.finiteQPoch (A * q ^ 2) (q ^ 2) n) /
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) n by
            rw [← hcancel]
            ring]
    rw [hfactor]
    have hcoeff : q ^ (7 * n ^ 2 + 5 * n) =
        q ^ (6 * n) * q ^ (7 * n ^ 2 - n) := hqpow.symm
    rw [hcoeff]
    ring

theorem qSeries_one_eq_one_sub_mul_q3Alt
    (A q : ℂ) :
    qSeries 1 A q =
      (1 - A * q ^ 2) * q3AltSeries (A * q ^ 2) q := by
  unfold qSeries q3AltSeries
  calc
    (∑' n : ℕ, qTerm 1 A q n) =
        ∑' n : ℕ, (1 - A * q ^ 2) * q3AltTerm (A * q ^ 2) q n :=
      tsum_congr (qTerm_one_eq_one_sub_mul_q3Alt A q)
    _ = _ := by rw [tsum_mul_left]

/-- The `i=3` instance of Sills' `Q` contiguous relation, in numerator
form.  All reindexing is justified by absolute convergence. -/
theorem qSeries_three_sub_two
    (A q : ℂ) (hq : ‖q‖ < 1) :
    qSeries 3 A q - qSeries 2 A q =
      A ^ 2 * q ^ 4 * (1 - A * q ^ 2) * (1 - A * q ^ 4) *
        q3AltSeries (A * q ^ 4) q := by
  have hthree := qTerm_summable 3 A q hq
  have htwo := qTerm_summable 2 A q hq
  have hfirst := qDifferenceFirstTerm_summable A q hq
  have hsecond := qDifferenceSecondTerm_summable A q hq
  have htail : Summable (fun n : ℕ => qDifferenceFirstTerm A q (n + 1)) :=
    (summable_nat_add_iff 1).2 hfirst
  have hsplit := hfirst.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, qDifferenceFirstTerm_zero, zero_add] at hsplit
  have hone := qTerm_summable 1 (A * q ^ 2) q hq
  unfold qSeries
  calc
    (∑' n : ℕ, qTerm 3 A q n) - ∑' n : ℕ, qTerm 2 A q n =
        ∑' n : ℕ, (qTerm 3 A q n - qTerm 2 A q n) :=
      (hthree.tsum_sub htwo).symm
    _ = ∑' n : ℕ, (qDifferenceFirstTerm A q n +
        qDifferenceSecondTerm A q n) :=
      tsum_congr (qTerm_three_sub_two A q)
    _ = (∑' n : ℕ, qDifferenceFirstTerm A q n) +
        ∑' n : ℕ, qDifferenceSecondTerm A q n := hfirst.tsum_add hsecond
    _ = (∑' n : ℕ, qDifferenceFirstTerm A q (n + 1)) +
        ∑' n : ℕ, qDifferenceSecondTerm A q n := by rw [hsplit]
    _ = ∑' n : ℕ, (qDifferenceFirstTerm A q (n + 1) +
        qDifferenceSecondTerm A q n) := (htail.tsum_add hsecond).symm
    _ = ∑' n : ℕ, (A ^ 2 * q ^ 4 * (1 - A * q ^ 2) *
        qTerm 1 (A * q ^ 2) q n) :=
      tsum_congr (qDifferenceFirst_succ_add_second A q hq)
    _ = A ^ 2 * q ^ 4 * (1 - A * q ^ 2) *
        (∑' n : ℕ, qTerm 1 (A * q ^ 2) q n) := by rw [tsum_mul_left]
    _ = A ^ 2 * q ^ 4 * (1 - A * q ^ 2) * (1 - A * q ^ 4) *
        q3AltSeries (A * q ^ 4) q := by
      have hs := qSeries_one_eq_one_sub_mul_q3Alt (A * q ^ 2) q
      unfold qSeries at hs
      rw [show (∑' n : ℕ, qTerm 1 (A * q ^ 2) q n) =
          (1 - A * q ^ 4) * q3AltSeries (A * q ^ 4) q by
        convert hs using 1 <;> (try rfl) <;> ring]
      ring

theorem q3AltSeries_sub_qSeries_two
    (A q : ℂ) (hq : ‖q‖ < 1) :
    q3AltSeries A q - qSeries 2 A q =
      A ^ 2 * q ^ 4 * (1 - A * q ^ 2) * (1 - A * q ^ 4) *
        q3AltSeries (A * q ^ 4) q := by
  rw [q3AltSeries_eq_qSeries_three A q hq]
  exact qSeries_three_sub_two A q hq

/-! ## Transfer of the Entry 4.3.1 seed from `i=3` to `i=2` -/

theorem qPochhammerInfinity_shift_four (A q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (A * q) q =
      (1 - A * q) * (1 - A * q ^ 2) * (1 - A * q ^ 3) *
        (1 - A * q ^ 4) *
        qPochhammerInfinity ((A * q ^ 4) * q) q := by
  have hs := qPochhammerInfinity_eq_finite_mul_shift (A * q) q hq 4
  rw [hs]
  norm_num [Upstream.finiteQPoch]
  ring

theorem f3_seed_of_entry431
    (x q : ℂ) (h : fRegularDomain (x * q) q) :
    qPochhammerInfinity ((x * q) * q) q * f3Series (x * q) q =
      q3AltSeries (x * q) q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hdom : Entry_4_3_1.correctedDomain x 0 q := by
    refine ⟨h.1, ?_⟩
    intro n
    exact finiteQPoch_ne_zero_of_infinity439
      (x * q ^ 2) (q ^ 2) hq2 (by
        convert h.2 using 1 <;> (try rfl) <;> ring) n
  convert f3_eq_q3Alt_of_entry431 x q hdom using 1 <;> (try rfl) <;> ring

/-- The `(d,k,i)=(2,3,2)` identity on the regular locus, obtained from
the already formalized `i=3` Bailey seed and the two contiguous relations. -/
theorem f2_seed_of_entry431
    (x q : ℂ) (h : fRegularDomain (x * q) q) :
    qPochhammerInfinity ((x * q) * q) q * f2Series (x * q) q =
      qSeries 2 (x * q) q := by
  let A : ℂ := x * q
  have hshift : fRegularDomain (A * q ^ 4) q := by
    convert fRegularDomain_shift (A * q ^ 2) q
      (fRegularDomain_shift A q h) using 1 <;> (try rfl) <;> ring
  have hseed := f3_seed_of_entry431 x q h
  have hseedShift := f3_seed_of_entry431 (x * q ^ 4) q (by
    convert hshift using 1 <;> (try rfl) <;> dsimp [A] <;> ring)
  have hseedShift' :
      qPochhammerInfinity (((x * q) * q ^ 4) * q) q *
          f3Series ((x * q) * q ^ 4) q =
        q3AltSeries ((x * q) * q ^ 4) q := by
    convert hseedShift using 1 <;> (try rfl) <;> ring
  have hf := fSeries_three_sub_two_shifted A q h
  have hQ := q3AltSeries_sub_qSeries_two A q h.1
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hp (m : ℕ) : Upstream.finiteQPoch (A * q) (q ^ 2) m ≠ 0 :=
    finiteQPoch_ne_zero_of_infinity439 (A * q) (q ^ 2) hq2 h.2 m
  have hhead : 1 - A * q ≠ 0 := by
    have hz := hp 1
    simpa [Upstream.finiteQPoch] using hz
  have hthird : 1 - A * q ^ 3 ≠ 0 := by
    have honeShift := fRegularDomain_shift A q h
    have hz := finiteQPoch_ne_zero_of_infinity439
      ((A * q ^ 2) * q) (q ^ 2) hq2 honeShift.2 1
    intro ht
    apply hz
    norm_num [Upstream.finiteQPoch]
    rw [show (A * q ^ 2) * q = A * q ^ 3 by ring, ht]
  have hcoef :
      qPochhammerInfinity (A * q) q *
          (A ^ 2 * q ^ 4 * (1 - A * q)⁻¹ * (1 - A * q ^ 3)⁻¹) =
        A ^ 2 * q ^ 4 * (1 - A * q ^ 2) * (1 - A * q ^ 4) *
          qPochhammerInfinity ((A * q ^ 4) * q) q := by
    rw [qPochhammerInfinity_shift_four A q h.1]
    field_simp [hhead, hthird]
  dsimp [A] at hseed hseedShift hf hQ hcoef ⊢
  calc
    qPochhammerInfinity ((x * q) * q) q * f2Series (x * q) q =
        qPochhammerInfinity ((x * q) * q) q * f3Series (x * q) q -
          qPochhammerInfinity ((x * q) * q) q *
            (f3Series (x * q) q - f2Series (x * q) q) := by ring
    _ = q3AltSeries (x * q) q -
        qPochhammerInfinity ((x * q) * q) q *
          ((x * q) ^ 2 * q ^ 4 * (1 - (x * q) * q)⁻¹ *
            (1 - (x * q) * q ^ 3)⁻¹ *
            f3Series ((x * q) * q ^ 4) q) := by rw [hseed, hf]
    _ = q3AltSeries (x * q) q -
        ((x * q) ^ 2 * q ^ 4 * (1 - (x * q) * q ^ 2) *
          (1 - (x * q) * q ^ 4) *
          qPochhammerInfinity (((x * q) * q ^ 4) * q) q) *
          f3Series ((x * q) * q ^ 4) q := by
      rw [show qPochhammerInfinity ((x * q) * q) q *
            (((x * q) ^ 2 * q ^ 4 * (1 - (x * q) * q)⁻¹ *
              (1 - (x * q) * q ^ 3)⁻¹) *
              f3Series ((x * q) * q ^ 4) q) =
          (qPochhammerInfinity ((x * q) * q) q *
            ((x * q) ^ 2 * q ^ 4 * (1 - (x * q) * q)⁻¹ *
              (1 - (x * q) * q ^ 3)⁻¹)) *
              f3Series ((x * q) * q ^ 4) q by ring,
        hcoef]
    _ = q3AltSeries (x * q) q -
        ((x * q) ^ 2 * q ^ 4 * (1 - (x * q) * q ^ 2) *
          (1 - (x * q) * q ^ 4) *
          q3AltSeries ((x * q) * q ^ 4) q) := by
      rw [show ((x * q) ^ 2 * q ^ 4 * (1 - (x * q) * q ^ 2) *
              (1 - (x * q) * q ^ 4) *
              qPochhammerInfinity (((x * q) * q ^ 4) * q) q) *
              f3Series ((x * q) * q ^ 4) q =
            ((x * q) ^ 2 * q ^ 4 * (1 - (x * q) * q ^ 2) *
              (1 - (x * q) * q ^ 4)) *
              (qPochhammerInfinity (((x * q) * q ^ 4) * q) q *
                f3Series ((x * q) * q ^ 4) q) by ring,
        hseedShift']
    _ = qSeries 2 (x * q) q := by rw [← hQ]; ring

/-! ## Exact parameter bridges to the source display -/

theorem correctedLeftTerm_eq_one_sub_mul_f2
    (x q : ℂ) (n : ℕ)
    (hx : 1 - x * q ^ 2 ≠ 0)
    (ha : Upstream.finiteQPoch (x * q ^ 4) (q ^ 2) n ≠ 0)
    (hq : Upstream.finiteQPoch q q n ≠ 0) :
    correctedLeftTerm (x * q ^ 2) q n =
      (1 - x * q ^ 2) * f2Term (x * q) q n := by
  have hshift := finiteQPoch_parameter_shift
    (x * q ^ 2) (q ^ 2) n
  have hparameter :
      (x * q ^ 2) * q ^ 2 = x * q ^ 4 := by ring
  rw [hparameter] at hshift
  have hprefix :
      (1 - x * q ^ 2) *
          Upstream.finiteQPoch (x * q ^ 4) (q ^ 2) n =
        Upstream.finiteQPoch (x * q ^ 2) (q ^ 2) (n + 1) := by
    calc
      _ = (1 - x * q ^ 2 * (q ^ 2) ^ n) *
          Upstream.finiteQPoch (x * q ^ 2) (q ^ 2) n := hshift
      _ = _ := by
        rw [Upstream.finiteQPoch_succ]
        ring
  unfold correctedLeftTerm f2Term
  rw [show (x * q) * q = x * q ^ 2 by ring,
    show (x * q ^ 2) * q ^ 2 = x * q ^ 4 by ring,
    show (x * q ^ 2) ^ n * q ^ (n ^ 2) =
      (x * q) ^ n * q ^ (n ^ 2 + n) by
        rw [mul_pow, mul_pow, pow_add]
        ring]
  rw [← hprefix]
  field_simp [hx, ha, hq]

theorem rightTerm_eq_q2Term
    (x q : ℂ) (n : ℕ) :
    rightTerm (x * q ^ 2) q n = qTerm 2 (x * q) q n := by
  unfold rightTerm qTerm
  norm_num
  congr 1 <;> ring

theorem regularCorrectedIdentity
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (haInf : qPochhammerInfinity a (q ^ 2) ≠ 0) :
    correctedStatement a q := by
  let x : ℂ := a / q ^ 2
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hxq2 : x * q ^ 2 = a := by
    dsimp [x]
    field_simp
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfinite : ∀ n : ℕ, Upstream.finiteQPoch a (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_infinity439 a (q ^ 2) hq2 haInf
  have hhead : 1 - a ≠ 0 := by
    have hz := hfinite 1
    simpa [Upstream.finiteQPoch] using hz
  have hshifted : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n ≠ 0 :=
    finiteQPoch_shift_ne_zero a (q ^ 2) hfinite
  have hEuler : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq
  have hFdom : fRegularDomain (x * q) q := by
    refine ⟨hq, ?_⟩
    convert haInf using 1 <;> (try rfl) <;> rw [← hxq2] <;> ring
  have hseed := f2_seed_of_entry431 x q hFdom
  have hleft : correctedLeftSeries a q =
      (1 - a) * f2Series (x * q) q := by
    unfold correctedLeftSeries f2Series
    calc
      (∑' n : ℕ, correctedLeftTerm a q n) =
          ∑' n : ℕ, correctedLeftTerm (x * q ^ 2) q n := by rw [hxq2]
      _ = ∑' n : ℕ, (1 - x * q ^ 2) * f2Term (x * q) q n := by
        apply tsum_congr
        intro n
        exact correctedLeftTerm_eq_one_sub_mul_f2 x q n
          (by convert hhead using 1 <;> (try rfl) <;> rw [← hxq2])
          (by convert hshifted n using 1 <;> (try rfl) <;> rw [← hxq2] <;> ring)
          (hEuler n)
      _ = (1 - x * q ^ 2) * ∑' n : ℕ, f2Term (x * q) q n := by
        rw [tsum_mul_left]
      _ = _ := by rw [hxq2]
  have hright : rightSeries a q = qSeries 2 (x * q) q := by
    unfold rightSeries qSeries
    calc
      (∑' n : ℕ, rightTerm a q n) =
          ∑' n : ℕ, rightTerm (x * q ^ 2) q n := by rw [hxq2]
      _ = ∑' n : ℕ, qTerm 2 (x * q) q n :=
        tsum_congr (rightTerm_eq_q2Term x q)
  have hproduct :
      (1 - a) * qPochhammerInfinity (a * q) q =
        qPochhammerInfinity a q := by
    have hs := qPochhammerInfinity_eq_finite_mul_shift a q hq 1
    rw [hs]
    norm_num [Upstream.finiteQPoch]
  unfold correctedStatement
  rw [hleft, hright]
  calc
    qPochhammerInfinity (a * q) q *
        ((1 - a) * f2Series (x * q) q) =
      qPochhammerInfinity a q * f2Series (x * q) q := by
        rw [← hproduct]
        ring
    _ = qSeries 2 (x * q) q := by
      convert hseed using 1 <;> (try rfl) <;> rw [← hxq2] <;> ring

theorem correctedLeftTerm_cleared_bridge
    (a q : ℂ) (h : correctedDomain a q) (n : ℕ) :
    qPochhammerInfinity (a * q) q * correctedLeftTerm a q n =
      clearedLeftTerm a q n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hsplit := qPochhammerInfinity_even_odd (a * q) q h.1
  have heven := qPochhammerInfinity_eq_finite_mul_shift
    (a * q ^ 2) (q ^ 2) hq2 n
  unfold correctedLeftTerm clearedLeftTerm oddInfinity evenTail
  rw [hsplit]
  rw [show (a * q) * q = a * q ^ 2 by ring]
  rw [heven]
  have htail : (a * q ^ 2) * (q ^ 2) ^ n =
      a * q ^ (2 * n + 2) := by
    rw [← pow_mul, show 2 * n + 2 = 2 + 2 * n by omega, pow_add]
    ring
  rw [htail]
  field_simp [h.2 n]

theorem correctedLeftSeries_cleared_bridge
    (a q : ℂ) (h : correctedDomain a q) :
    qPochhammerInfinity (a * q) q * correctedLeftSeries a q =
      clearedLeftSeries a q := by
  unfold correctedLeftSeries clearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (correctedLeftTerm_cleared_bridge a q h)

theorem regularClearedIdentity
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (haInf : qPochhammerInfinity a (q ^ 2) ≠ 0) :
    clearedStatement a q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hall : ∀ n : ℕ, Upstream.finiteQPoch a (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_infinity439 a (q ^ 2) hq2 haInf
  have hdom : correctedDomain a q := by
    refine ⟨hq, finiteQPoch_shift_ne_zero a (q ^ 2) hall⟩
  have hreg := regularCorrectedIdentity a q hq hq0 haInf
  unfold correctedStatement at hreg
  unfold clearedStatement
  rw [← correctedLeftSeries_cleared_bridge a q hdom]
  exact hreg

theorem clearedIdentity_zero_base (a : ℂ) : clearedStatement a 0 := by
  unfold clearedStatement clearedLeftSeries rightSeries
  apply tsum_congr
  intro n
  cases n with
  | zero =>
      simp [clearedLeftTerm, rightTerm, oddInfinity, evenTail,
        qPochhammerInfinity, qPochhammerFactor]
  | succ n =>
      simp [clearedLeftTerm, rightTerm, oddInfinity, evenTail,
        qPochhammerInfinity, qPochhammerFactor,
        pow_succ]

theorem evenTail_eq_denominatorTail (a q : ℂ) (n : ℕ) :
    evenTail a q n =
      Entry_4_2_16.denominatorTail (-a) (q ^ 2) n := by
  unfold evenTail Entry_4_2_16.denominatorTail
  congr 1
  rw [← pow_mul, show 2 * n + 2 = 2 + 2 * n by omega, pow_add]
  ring

theorem continuous_evenTail_parameter
    (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Continuous (fun a : ℂ => evenTail a q n) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := Entry_4_2_16.continuous_denominatorTail_parameter (q ^ 2) hq2 n
  first | exact h.comp continuous_neg
        | (have hsimpa_aux := h.comp continuous_neg; simp [evenTail_eq_denominatorTail, Continuous] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := h.comp continuous_neg; simp [evenTail_eq_denominatorTail, Continuous] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta evenTail_eq_denominatorTail; simpa [evenTail_eq_denominatorTail, Continuous] using h.comp continuous_neg)
        | (delta Continuous; simpa [evenTail_eq_denominatorTail, Continuous] using h.comp continuous_neg)
        | simpa [evenTail_eq_denominatorTail, Continuous] using h.comp continuous_neg

theorem continuous_oddInfinity_parameter
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Continuous (fun a : ℂ => oddInfinity a q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hbase := Entry_4_2_1.continuous_aqPochhammerInfinity (q ^ 2) hq2
  have hc := hbase.comp (continuous_id.div_const q)
  have heq : (fun a : ℂ => oddInfinity a q) =
      (fun a : ℂ => qPochhammerInfinity (a * q ^ 2) (q ^ 2)) ∘
        (fun a : ℂ => a / q) := by
    funext a
    unfold oddInfinity
    dsimp only [Function.comp_apply]
    congr 1
    field_simp [hq0]
  rw [heq]
  exact hc

theorem continuous_clearedLeftSeries_parameter
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Continuous (fun a : ℂ => clearedLeftSeries a q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let K : ℝ := R
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := hR0
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Ct, hCt0, hCt⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound (q ^ 2) hq2 R hR0
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
  have hoddCont := continuous_oddInfinity_parameter q hq hq0
  obtain ⟨Co, hCo⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hoddCont.continuousOn
  let Co' : ℝ := max 0 Co
  let D : ℝ := Co' * Ct * Cq
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedLeftTerm x q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold clearedLeftTerm
      exact (((((continuous_id.pow n).mul continuous_const).mul
        hoddCont).mul (continuous_evenTail_parameter q hq n)).div_const _).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxpow : ‖x‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg x) hxR n
      have hodd : ‖oddInfinity x q‖ ≤ Co' :=
        (hCo x hx).trans (le_max_right 0 Co)
      have htail : ‖evenTail x q n‖ ≤ Ct := by
        rw [evenTail_eq_denominatorTail]
        exact hCt (-x) (by simpa using hxR) n
      unfold clearedLeftTerm
      simp only [div_eq_mul_inv, norm_mul, norm_pow]
      have h1 :
          ((‖x‖ ^ n * ‖q‖ ^ (n ^ 2)) * ‖oddInfinity x q‖) *
              ‖evenTail x q n‖ ≤
            ((K ^ n * ‖q‖ ^ (n ^ 2)) * Co') * Ct := by
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul hxpow le_rfl (by positivity) (by positivity))
            hodd (norm_nonneg _) (by positivity))
          htail (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
      convert h2 using 1 <;> (try rfl) <;> dsimp [D, K] <;> ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [clearedLeftSeries] using
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

theorem continuous_rightSeries_parameter
    (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => rightSeries a q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let P : ℝ := 1 + R * ‖q‖
  let K : ℝ := P * R ^ 3
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hK0 : 0 ≤ K := mul_nonneg hP0 (by positivity)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  let D : ℝ := (1 + R ^ 2) * Cq
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, rightTerm x q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold rightTerm
      have hp : Continuous (fun x : ℂ =>
          Upstream.finiteQPoch (x * q) (q ^ 2) n) :=
        (RNotes.PartII.Chapter03.Entry_3_4_2.continuous_finiteQPoch_parameter
          (q ^ 2) n).comp (continuous_id.mul continuous_const)
      have hf : Continuous (fun x : ℂ =>
          1 - x ^ 2 * q ^ (8 * n + 2)) := by fun_prop
      have hc : Continuous (fun x : ℂ => rightTerm x q n) := by
        unfold rightTerm
        exact (((((continuous_const.mul hp).mul hf).mul
          (continuous_id.pow (3 * n))).mul continuous_const).div_const _)
      exact hc.continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hfinite := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
        q (q ^ 2) x R hq2 hR0 hxR n
      have hfinite' :
          ‖Upstream.finiteQPoch (x * q) (q ^ 2) n‖ ≤ P ^ n := by
        simpa [P] using hfinite
      have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) hxR 2
      have hfactor : ‖1 - x ^ 2 * q ^ (8 * n + 2)‖ ≤ 1 + R ^ 2 := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖x ^ 2 * q ^ (8 * n + 2)‖ := norm_sub_le _ _
          _ ≤ 1 + R ^ 2 := by
            rw [norm_one, norm_mul, norm_pow, norm_pow]
            have hp : ‖q‖ ^ (8 * n + 2) ≤ 1 :=
              pow_le_one₀ (norm_nonneg q) hq.le
            nlinarith [mul_le_mul hx2 hp (by positivity) (by positivity)]
      have hxpow : ‖x‖ ^ (3 * n) ≤ R ^ (3 * n) :=
        pow_le_pow_left₀ (norm_nonneg x) hxR (3 * n)
      have hcoef :
          ‖Upstream.finiteQPoch (x * q) (q ^ 2) n‖ * ‖x‖ ^ (3 * n) ≤
            K ^ n := by
        calc
          _ ≤ P ^ n * R ^ (3 * n) := mul_le_mul hfinite' hxpow
            (by positivity) (by positivity)
          _ = K ^ n := by
            dsimp [K]
            rw [mul_pow, ← pow_mul]
      have hexp : n ^ 2 ≤ 7 * n ^ 2 := by omega
      have hweight : ‖q‖ ^ (7 * n ^ 2) ≤ ‖q‖ ^ (n ^ 2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
      unfold rightTerm
      simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow]
      have h1 :
          (((1 * ‖Upstream.finiteQPoch (x * q) (q ^ 2) n‖) *
              ‖1 - x ^ 2 * q ^ (8 * n + 2)‖) * ‖x‖ ^ (3 * n)) *
              ‖q‖ ^ (7 * n ^ 2) ≤
            (K ^ n * (1 + R ^ 2)) * ‖q‖ ^ (n ^ 2) := by
        calc
          _ = (‖Upstream.finiteQPoch (x * q) (q ^ 2) n‖ *
              ‖x‖ ^ (3 * n)) *
              ‖1 - x ^ 2 * q ^ (8 * n + 2)‖ *
              ‖q‖ ^ (7 * n ^ 2) := by ring
          _ ≤ (K ^ n * (1 + R ^ 2)) * ‖q‖ ^ (n ^ 2) := by
            gcongr
      have h2 := mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
      convert h2 using 1 <;> (try rfl) <;> dsimp [D] <;> ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [rightSeries] using
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

def regularExceptional (q : ℂ) : Set ℂ :=
  Set.range (fun m : ℕ => ((q ^ 2) ^ m)⁻¹)

theorem regularExceptional_countable (q : ℂ) :
    (regularExceptional q).Countable :=
  Set.countable_range _

theorem regularParameters_dense (q : ℂ) :
    Dense (regularExceptional q)ᶜ :=
  (regularExceptional_countable q).dense_compl ℂ

theorem finitePrefixAdmissible_of_not_mem
    (a q : ℂ) (ha : a ∉ regularExceptional q) :
    ∀ n : ℕ, Upstream.finiteQPoch a (q ^ 2) n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro m
  change 1 - a * (q ^ 2) ^ m ≠ 0
  intro hz
  have hmul : a * (q ^ 2) ^ m = 1 := (sub_eq_zero.mp hz).symm
  have hpow : (q ^ 2) ^ m ≠ 0 := by
    intro hp
    rw [hp, mul_zero] at hmul
    norm_num at hmul
  have hvalue : a = ((q ^ 2) ^ m)⁻¹ := by
    field_simp [hpow]
    exact hmul
  apply ha
  exact ⟨m, hvalue.symm⟩

theorem regularInfinity_ne_zero_of_not_mem
    (a q : ℂ) (hq : ‖q‖ < 1) (ha : a ∉ regularExceptional q) :
    qPochhammerInfinity a (q ^ 2) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch a (q ^ 2) hq2
    (finitePrefixAdmissible_of_not_mem a q ha)

/-- The corrected identity after minimal denominator clearing, valid for
every complex parameter on the Chapter 4 disk. -/
theorem correctedIdentity (a q : ℂ) (hq : sourceDomain a q) :
    clearedStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact clearedIdentity_zero_base a
  · have hclosure : a ∈ closure (regularExceptional q)ᶜ := by
      rw [(regularParameters_dense q).closure_eq]
      exact Set.mem_univ a
    obtain ⟨u, huMem, huLim⟩ := mem_closure_iff_seq_limit.mp hclosure
    have hseq : ∀ j : ℕ,
        clearedLeftSeries (u j) q = rightSeries (u j) q := by
      intro j
      exact regularClearedIdentity (u j) q hq hq0
        (regularInfinity_ne_zero_of_not_mem (u j) q hq (huMem j))
    have hL :=
      (continuous_clearedLeftSeries_parameter q hq hq0).continuousAt.tendsto.comp
        huLim
    have hR :=
      (continuous_rightSeries_parameter q hq).continuousAt.tendsto.comp huLim
    have hR' : Tendsto (fun j : ℕ => clearedLeftSeries (u j) q)
        atTop (𝓝 (rightSeries a q)) := by
      convert hR using 1 <;> (try rfl)
      funext j
      exact hseq j
    exact tendsto_nhds_unique hL hR'

/-- Recovery of the corrected ordinary-quotient display on its genuine
semantic domain. -/
theorem identity (a q : ℂ) (h : correctedDomain a q) :
    correctedStatement a q := by
  unfold correctedStatement
  rw [correctedLeftSeries_cleared_bridge a q h]
  exact correctedIdentity a q h.1

theorem correctedLeftTerm_summable
    (a q : ℂ) (h : correctedDomain a q) :
    Summable (correctedLeftTerm a q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have haInf := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (a * q ^ 2) (q ^ 2) hq2 h.2
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q h.1
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q ^ 2) (q ^ 2) hq2 haInf
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q h.1 hEuler
  let K : ℝ := ‖a‖
  let D : ℝ := Ca * Cq
  have hK0 : 0 ≤ K := norm_nonneg a
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 h.1).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  unfold correctedLeftTerm
  simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
  have hbase :
      ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) ≤ K ^ n * ‖q‖ ^ (n ^ 2) := by
    rfl
  have h1 := mul_le_mul hbase (hCa n) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
  convert h2 using 1 <;> (try rfl) <;> (try dsimp [D, K]) <;> ring

theorem rightTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (rightTerm a q) := by
  by_cases hq0 : q = 0
  · subst q
    have hs := qTerm_summable 2 0 0 (by norm_num)
    apply hs.congr
    intro n
    cases n <;> simp [rightTerm, qTerm, Upstream.finiteQPoch, pow_succ]
  · let x : ℂ := a / q ^ 2
    have hx : x * q ^ 2 = a := by
      dsimp [x]
      field_simp [pow_ne_zero 2 hq0]
    have hs := qTerm_summable 2 (x * q) q hq
    apply hs.congr
    intro n
    rw [← rightTerm_eq_q2Term x q n, hx]

end

end RNotes.PartII.Chapter04.Entry_4_3_9


