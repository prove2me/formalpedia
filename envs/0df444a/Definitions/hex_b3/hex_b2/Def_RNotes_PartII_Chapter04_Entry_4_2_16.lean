-- Prove2me | Definitions.hex_b3.hex_b2.Def_RNotes_PartII_Chapter04_Entry_4_2_16
-- name    : RNotes_PartII_Chapter04_Entry_4_2_16
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:52:10.758859+00:00
-- url     : https://prove2.me/theorems/b3b28d0f-f5c6-549d-bbad-ba4d712211eb
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_16
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_16` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 39 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_16 of the rnote repository at 10f18208.

import Definitions.hex_c9.hex_2c.Def_RNotes_PartII_Chapter04_Entry_4_2_16_WatsonLimit
import Definitions.hex_ee.hex_9c.Def_RNotes_PartII_Chapter04_Entry_4_2_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.16

Entry 4.2.16, notebook page 202 and printed page 89, states a two-parameter
Watson limit.  The phrase "any complex numbers" omits both removable
singularities in the displayed zeroth summand and genuine zero denominators
in later summands.  The definitions below keep the literal display separate
from the polynomial very-well-poised continuation used by the proof.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_16

open RNotes
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open scoped BigOperators

/-- The chapter disk, with no parameter exclusions added. -/
def printedDomain (_a _b q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The maximal ordinary quotient locus for the corrected summands. -/
def correctedDomain (a b q : ℂ) : Prop :=
  printedDomain a b q ∧
    (∀ n : ℕ, Upstream.finiteQPoch (-a * q) q n ≠ 0) ∧
    (∀ n : ℕ, Upstream.finiteQPoch (-b * q) q n ≠ 0)

/-- Ordinary division in the source display also requires its negative-index
factor and the two linear zeroth-term denominators to be nonzero. -/
def literalDomain (a b q : ℂ) : Prop :=
  correctedDomain a b q ∧ 1 - a * b ≠ 0 ∧
    1 + a ≠ 0 ∧ 1 + b ≠ 0

/-- The smaller regular locus on which the finite Watson derivation is valid. -/
def watsonDomain (a b q : ℂ) : Prop :=
  printedDomain a b q ∧ Watson.StaticRegular a b q

theorem watsonDomain_subset_literalDomain
    {a b q : ℂ} (h : watsonDomain a b q) : literalDomain a b q := by
  have ha : 1 + a ≠ 0 := by
    have hneg := h.2.negA 1
    simpa [Upstream.finiteQPoch] using hneg
  have hb : 1 + b ≠ 0 := by
    have hneg := h.2.negB 1
    simpa [Upstream.finiteQPoch] using hneg
  exact ⟨⟨h.1, h.2.negAq, h.2.negBq⟩,
    h.2.one_sub_ab_ne, ha, hb⟩

theorem literalDomain_subset_correctedDomain
    {a b q : ℂ} (h : literalDomain a b q) : correctedDomain a b q :=
  h.1

/-- The source's `(a*b*q;q)_(n-1)`, including its reciprocal interpretation
at `n=0`. -/
noncomputable def shiftedProduct (a b q : ℂ) : ℕ → ℂ
  | 0 => (1 - a * b)⁻¹
  | n + 1 => Upstream.finiteQPoch (a * b * q) q n

/-- Ramanujan's exponent `n(3n+1)/2`. -/
abbrev sourceExponent := Entry_4_2_3.sourceExponent

theorem sourceExponent_eq_printed (n : ℕ) :
    sourceExponent n = n * (3 * n + 1) / 2 :=
  Entry_4_2_3.sourceExponent_eq_printed n

/-- The summand on the left of the source identity. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * b ^ n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch (-a * q) q n *
      Upstream.finiteQPoch (-b * q) q n)

/-- The unilateral series on the left of Entry 4.2.16. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The right summand after combining all removable first factors. -/
noncomputable def correctedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  vwpContinuation (a * b) q n *
      Upstream.finiteQPoch (-a) q n *
      Upstream.finiteQPoch (-b) q n *
      (-1 : ℂ) ^ n * a ^ n * b ^ n * q ^ sourceExponent n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-a * q) q n *
      Upstream.finiteQPoch (-b * q) q n)

/-- The analytically corrected right series, whose zeroth term is one. -/
noncomputable def correctedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, correctedRightTerm a b q n

/-! ## Absolute convergence on the corrected source domain -/

/-- The left series is absolutely convergent wherever its two genuine
denominator families are nonzero.  Uniform bounds for their reciprocal
finite products leave a quadratic theta majorant. -/
theorem leftTerm_summable (a b q : ℂ) (hdom : correctedDomain a b q) :
    Summable (leftTerm a b q) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter01.Heine.norm_sq_lt_one q hdom.1
  have haInf : qPochhammerInfinity (-a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-a * q) q hdom.1 hdom.2.1
  have hbInf : qPochhammerInfinity (-b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q) q hdom.1 hdom.2.2
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-a * q) q hdom.1 haInf
  obtain ⟨Cb, hCb⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-b * q) q hdom.1 hbInf
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (Upstream.finiteQPoch (-a * q) q 0)⁻¹).trans (hCa 0)
  have hCb0 : 0 ≤ Cb :=
    (norm_nonneg (Upstream.finiteQPoch (-b * q) q 0)⁻¹).trans (hCb 0)
  have hmajor : Summable (fun n : ℕ =>
      (Ca * Cb) * ‖thetaNatTerm (a * b * q) (q ^ 2) n‖) :=
    (summable_thetaNatTerm (a * b * q) (q ^ 2) hq2).norm.mul_left
      (Ca * Cb)
  apply hmajor.of_norm_bounded
  intro n
  rw [leftTerm, Watson.sourceWeight_eq_thetaNatTerm,
    div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul]
  calc
    ‖thetaNatTerm (a * b * q) (q ^ 2) n‖ *
          (‖(Upstream.finiteQPoch (-b * q) q n)⁻¹‖ *
            ‖(Upstream.finiteQPoch (-a * q) q n)⁻¹‖) ≤
        ‖thetaNatTerm (a * b * q) (q ^ 2) n‖ * (Cb * Ca) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hCb n) (hCa n) (norm_nonneg _) hCb0)
        (norm_nonneg _)
    _ = (Ca * Cb) * ‖thetaNatTerm (a * b * q) (q ^ 2) n‖ := by ring

/-- The polynomial very-well-poised factor is uniformly bounded in its
summation index.  This is the point at which the removable value `a*b=1`
is retained instead of being divided out. -/
theorem exists_vwpContinuation_norm_bound (A q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖vwpContinuation A q n‖ ≤ C := by
  obtain ⟨P, hP⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (A * q) q hq
  have hP0 : 0 ≤ P :=
    (norm_nonneg (Upstream.finiteQPoch (A * q) q 0)).trans (hP 0)
  refine ⟨max 1 ((1 + ‖A‖) * P), by positivity, ?_⟩
  intro n
  cases n with
  | zero =>
      simp [vwpContinuation]
  | succ n =>
      rw [vwpContinuation, norm_mul]
      apply (mul_le_mul
        (show ‖1 - A * q ^ (2 * (n + 1))‖ ≤ 1 + ‖A‖ by
          calc
            _ ≤ ‖(1 : ℂ)‖ + ‖A * q ^ (2 * (n + 1))‖ := norm_sub_le _ _
            _ ≤ 1 + ‖A‖ := by
              rw [norm_one, norm_mul, norm_pow]
              have hpow : ‖q‖ ^ (2 * (n + 1)) ≤ 1 :=
                pow_le_one₀ (norm_nonneg q) hq.le
              nlinarith [mul_le_of_le_one_right (norm_nonneg A) hpow])
        (hP n) (norm_nonneg _) (by positivity)).trans
      exact le_max_right _ _

/-- The corrected right series is absolutely convergent on its semantic
domain.  Bounded finite numerator products and the polynomial
very-well-poised factor leave Entry 4.2.3's quadratic source exponent. -/
theorem correctedRightTerm_summable
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    Summable (correctedRightTerm a b q) := by
  have haDen : Entry_4_2_3.DenominatorAdmissible a q := by
    simpa [Entry_4_2_3.DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hdom.2.1
  have hbDen : Entry_4_2_3.DenominatorAdmissible b q := by
    simpa [Entry_4_2_3.DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hdom.2.2
  obtain ⟨Cv, hCv0, hCv⟩ :=
    exists_vwpContinuation_norm_bound (a * b) q hdom.1
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-a) q hdom.1
  obtain ⟨Cb, hCb⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-b) q hdom.1
  obtain ⟨Cd, hCdpos, hCd⟩ :=
    Entry_4_2_3.exists_tripleDenominatorCoefficient_norm_bound
      a b q hdom.1 haDen hbDen
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (Upstream.finiteQPoch (-a) q 0)).trans (hCa 0)
  have hCb0 : 0 ≤ Cb :=
    (norm_nonneg (Upstream.finiteQPoch (-b) q 0)).trans (hCb 0)
  let C : ℝ := Cv * Ca * Cb * Cd
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hdom.1 (by norm_num)
  let z : ℂ := a * b * q ^ 2
  have hmajor : Summable (fun n : ℕ =>
      C * ‖thetaNatTerm z (q ^ 3) n‖) :=
    (summable_thetaNatTerm z (q ^ 3) hq3).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hweight := congrArg norm
    (Entry_4_2_3.sourceWeight_eq_theta (a * b) q n)
  simp only [norm_mul, norm_pow] at hweight
  have hnum :
      ‖vwpContinuation (a * b) q n‖ *
          ‖Upstream.finiteQPoch (-a) q n‖ *
          ‖Upstream.finiteQPoch (-b) q n‖ ≤ Cv * Ca * Cb := by
    exact mul_le_mul
      (mul_le_mul (hCv n) (hCa n) (norm_nonneg _) hCv0)
      (hCb n) (norm_nonneg _) (mul_nonneg hCv0 hCa0)
  have hpower :
      ‖a‖ ^ n * ‖b‖ ^ n * ‖q‖ ^ sourceExponent n =
        ‖thetaNatTerm z (q ^ 3) n‖ := by
    dsimp [z]
    rw [← mul_pow]
    exact hweight
  unfold correctedRightTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow]
  rw [show
      (Upstream.finiteQPoch q q n *
        Upstream.finiteQPoch (-a * q) q n *
        Upstream.finiteQPoch (-b * q) q n)⁻¹ =
      Entry_4_2_3.tripleDenominatorCoefficient a b q n by rfl]
  calc
    ‖vwpContinuation (a * b) q n‖ *
          ‖Upstream.finiteQPoch (-a) q n‖ *
          ‖Upstream.finiteQPoch (-b) q n‖ * 1 * ‖a‖ ^ n * ‖b‖ ^ n *
          ‖q‖ ^ sourceExponent n *
          ‖Entry_4_2_3.tripleDenominatorCoefficient a b q n‖ =
        (‖vwpContinuation (a * b) q n‖ *
          ‖Upstream.finiteQPoch (-a) q n‖ *
          ‖Upstream.finiteQPoch (-b) q n‖) *
        (‖a‖ ^ n * ‖b‖ ^ n * ‖q‖ ^ sourceExponent n) *
          ‖Entry_4_2_3.tripleDenominatorCoefficient a b q n‖ := by ring
    _ ≤ (Cv * Ca * Cb) *
        (‖a‖ ^ n * ‖b‖ ^ n * ‖q‖ ^ sourceExponent n) * Cd := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hnum (by positivity))
        (hCd n) (norm_nonneg _) (by positivity)
    _ = C * ‖thetaNatTerm z (q ^ 3) n‖ := by
      rw [hpower]
      dsimp [C]
      ring

/-- Separating the regularized zeroth summand gives the source-equivalent
`1 +` tail form without invoking the Watson identity. -/
theorem correctedRightSeries_eq_one_add_tail
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    correctedRightSeries a b q =
      1 + ∑' n : ℕ, correctedRightTerm a b q (n + 1) := by
  have hs := correctedRightTerm_summable a b q hdom
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hzero : correctedRightTerm a b q 0 = 1 := by
    simp [correctedRightTerm, vwpContinuation, Upstream.finiteQPoch,
      Entry_4_2_3.sourceExponent, RNotesQseries.triangular]
  simp only [Finset.sum_range_one, hzero] at hsplit
  simpa [correctedRightSeries] using hsplit.symm

/-- The analytic identity after removable factors have been combined. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * b * q) q * leftSeries a b q =
    correctedRightSeries a b q

/-- The right summand with the negative q-Pochhammer index and both linear
denominators left exactly as printed. -/
noncomputable def literalRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * shiftedProduct a b q n *
      (1 - a * b * q ^ (2 * n)) * a ^ n * b ^ n *
      q ^ sourceExponent n /
    (Upstream.finiteQPoch q q n *
      (1 + a * q ^ n) * (1 + b * q ^ n))

/-- The source right series before multiplying by its two outside head
factors. -/
noncomputable def literalRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q n

/-- Entry 4.2.16 read with ordinary division and the source's negative-index
q-Pochhammer convention. -/
noncomputable def literalStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * b * q) q * leftSeries a b q =
    (1 + a) * (1 + b) * literalRightSeries a b q

/-- The printed parameter range permits a genuine zero in `(-a*q;q)_1`. -/
theorem printedDomain_allows_zero_left_denominator :
    printedDomain (-2) 1 (1 / 2) ∧
      Upstream.finiteQPoch
        (-((-2 : ℂ)) * (1 / 2)) (1 / 2) 1 = 0 := by
  constructor
  · norm_num [printedDomain, Complex.norm_real]
  · norm_num [Upstream.finiteQPoch]

/-- The same specialization is a genuine pole rather than a removable
zero-over-zero presentation. -/
theorem printedDomain_allows_genuine_left_pole :
    ((-2 : ℂ) ^ 1 * 1 ^ 1 * (1 / 2) ^ (1 ^ 2) ≠ 0) ∧
      Upstream.finiteQPoch
          (-((-2 : ℂ)) * (1 / 2)) (1 / 2) 1 *
        Upstream.finiteQPoch
          (-(1 : ℂ) * (1 / 2)) (1 / 2) 1 = 0 := by
  constructor <;> norm_num [Upstream.finiteQPoch]

/-- The printed range also permits the removable negative-index pole
`(a*b*q;q)_(-1)=1/(1-a*b)`. -/
theorem printedDomain_allows_negative_index_pole :
    printedDomain 1 1 (1 / 2) ∧ (1 : ℂ) - 1 * 1 = 0 := by
  constructor
  · norm_num [printedDomain, Complex.norm_real]
  · norm_num

/-- The outside prefactor does not give ordinary quotient meaning to the
zeroth right summand when one of its displayed linear denominators vanishes. -/
theorem printedDomain_allows_zero_linear_denominator :
    printedDomain (-1) 1 (1 / 2) ∧ (1 : ℂ) + (-1) = 0 := by
  constructor
  · norm_num [printedDomain, Complex.norm_real]
  · norm_num

theorem printedDomain_failures :
    (∃ a b q : ℂ, printedDomain a b q ∧
      Upstream.finiteQPoch (-a * q) q 1 = 0) ∧
      (∃ a b q : ℂ, printedDomain a b q ∧ 1 - a * b = 0) ∧
      (∃ a b q : ℂ, printedDomain a b q ∧ 1 + a = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨-2, 1, 1 / 2, printedDomain_allows_zero_left_denominator⟩
  · exact ⟨1, 1, 1 / 2, printedDomain_allows_negative_index_pole⟩
  · exact ⟨-1, 1, 1 / 2, printedDomain_allows_zero_linear_denominator⟩

theorem correctedDomain_one_one
    (q : ℂ) (hq : ‖q‖ < 1) : correctedDomain 1 1 q := by
  refine ⟨hq, ?_, ?_⟩
  · intro n
    simpa using finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq n
  · intro n
    simpa using finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq n

theorem correctedDomain_not_subset_literalDomain :
    ∃ a b q : ℂ, correctedDomain a b q ∧ ¬literalDomain a b q := by
  refine ⟨1, 1, 1 / 2, correctedDomain_one_one (1 / 2) ?_, ?_⟩
  · norm_num [Complex.norm_real]
  · intro h
    exact h.2.1 (by norm_num)

theorem printedDomain_not_subset_correctedDomain :
    ∃ a b q : ℂ, printedDomain a b q ∧ ¬correctedDomain a b q := by
  refine ⟨-2, 1, 1 / 2, printedDomain_allows_zero_left_denominator.1, ?_⟩
  intro h
  exact (h.2.1 1) printedDomain_allows_zero_left_denominator.2

theorem leftTerm_eq_watson (a b q : ℂ) (n : ℕ) :
    leftTerm a b q n = Watson.sourceInfiniteTerm a b q n :=
  rfl

theorem correctedRightTerm_eq_watson (a b q : ℂ) (n : ℕ) :
    correctedRightTerm a b q n = Watson.thetaInfiniteTerm a b q n := by
  unfold correctedRightTerm Watson.thetaInfiniteTerm
  rw [Watson.sourceExponent_eq_entry423]
  simp only [div_eq_mul_inv]
  ring

@[simp] theorem correctedRightTerm_zero (a b q : ℂ) :
    correctedRightTerm a b q 0 = 1 := by
  simp [correctedRightTerm, vwpContinuation, Upstream.finiteQPoch,
    Entry_4_2_3.sourceExponent, RNotesQseries.triangular]

/-- Wherever every printed quotient is ordinary, combining the removable
factors gives the polynomial summand used by the corrected statement. -/
theorem correctedRightTerm_eq_mul_literalRightTerm
    (a b q : ℂ) (hdom : literalDomain a b q)
    (n : ℕ) :
    correctedRightTerm a b q n =
      (1 + a) * (1 + b) * literalRightTerm a b q n := by
  cases n with
  | zero =>
      have ha : 1 + a ≠ 0 := hdom.2.2.1
      have hb : 1 + b ≠ 0 := hdom.2.2.2
      unfold correctedRightTerm literalRightTerm shiftedProduct
      simp [vwpContinuation, Upstream.finiteQPoch]
      field_simp [hdom.2.1, ha, hb]
  | succ n =>
      have hqPoch := finiteEulerPochhammer_ne_zero q hdom.1.1 (n + 1)
      have haPoch := hdom.1.2.1 (n + 1)
      have hbPoch := hdom.1.2.2 (n + 1)
      have haLinear : 1 + a * q ^ (n + 1) ≠ 0 := by
        rw [Upstream.finiteQPoch_succ] at haPoch
        have h := right_ne_zero_of_mul haPoch
        convert h using 1 <;> (try rfl)
        rw [pow_succ]
        ring
      have hbLinear : 1 + b * q ^ (n + 1) ≠ 0 := by
        rw [Upstream.finiteQPoch_succ] at hbPoch
        have h := right_ne_zero_of_mul hbPoch
        convert h using 1 <;> (try rfl)
        rw [pow_succ]
        ring
      have hshiftA :
          Upstream.finiteQPoch (-a) q (n + 1) =
            (1 + a) * Upstream.finiteQPoch (-a * q) q n := by
        rw [Upstream.finiteQPoch_succ]
        simpa [mul_assoc, mul_comm] using
          (finiteQPoch_parameter_shift (-a) q n).symm
      have hshiftB :
          Upstream.finiteQPoch (-b) q (n + 1) =
            (1 + b) * Upstream.finiteQPoch (-b * q) q n := by
        rw [Upstream.finiteQPoch_succ]
        simpa [mul_assoc, mul_comm] using
          (finiteQPoch_parameter_shift (-b) q n).symm
      have hcorrectedDen :
          Upstream.finiteQPoch q q (n + 1) *
              Upstream.finiteQPoch (-a * q) q (n + 1) *
              Upstream.finiteQPoch (-b * q) q (n + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hqPoch haPoch) hbPoch
      have hliteralDen :
          Upstream.finiteQPoch q q (n + 1) *
              (1 + a * q ^ (n + 1)) *
              (1 + b * q ^ (n + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hqPoch haLinear) hbLinear
      unfold correctedRightTerm literalRightTerm shiftedProduct
      rw [vwpContinuation, hshiftA, hshiftB]
      rw [← mul_div_assoc]
      apply (div_eq_div_iff hcorrectedDen hliteralDen).2
      rw [Upstream.finiteQPoch_succ (-a * q) q n,
        Upstream.finiteQPoch_succ (-b * q) q n]
      ring

theorem correctedRightSeries_eq_mul_literalRightSeries
    (a b q : ℂ) (hdom : literalDomain a b q) :
    correctedRightSeries a b q =
      (1 + a) * (1 + b) * literalRightSeries a b q := by
  unfold correctedRightSeries literalRightSeries
  rw [tsum_congr (correctedRightTerm_eq_mul_literalRightTerm a b q hdom),
    tsum_mul_left]

theorem correctedStatement_nonzero
    (a b q : ℂ) (hq0 : q ≠ 0) (hdom : watsonDomain a b q) :
    correctedStatement a b q := by
  have hlimit := Watson.watsonLimitIdentity a b q hq0 hdom.1 hdom.2
  unfold correctedStatement leftSeries correctedRightSeries
  rw [tsum_congr (leftTerm_eq_watson a b q),
    tsum_congr (correctedRightTerm_eq_watson a b q)]
  exact hlimit.symm

theorem correctedStatement_zero (a b : ℂ) : correctedStatement a b 0 := by
  unfold correctedStatement leftSeries correctedRightSeries
  rw [tsum_congr (leftTerm_eq_watson a b 0),
    tsum_congr (correctedRightTerm_eq_watson a b 0)]
  simp [qPochhammerInfinity, qPochhammerFactor]

/-- The corrected identity on the finite Watson regular locus, before the
proof-only exclusions are removed by the continuity layer. -/
theorem identity_of_watsonDomain (a b q : ℂ) (hdom : watsonDomain a b q) :
    correctedStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact correctedStatement_zero a b
  · exact correctedStatement_nonzero a b q hq0 hdom

/-- On the literal source domain, the corrected statement is exactly the
printed display interpreted with its negative-index convention. -/
theorem relationToSource (a b q : ℂ) (hdom : literalDomain a b q) :
    correctedStatement a b q ↔ literalStatement a b q := by
  unfold correctedStatement literalStatement
  rw [correctedRightSeries_eq_mul_literalRightSeries a b q hdom]

/-- On the Watson regular locus, the finite specialization already proves the
literal source formula.  The full literal-domain capstone is obtained only
after the removable proof-route exclusions are removed by continuity. -/
theorem literalIdentity_of_watsonDomain
    (a b q : ℂ) (hdom : watsonDomain a b q) :
    literalStatement a b q :=
  (relationToSource a b q (watsonDomain_subset_literalDomain hdom)).mp
    (identity_of_watsonDomain a b q hdom)

end RNotes.PartII.Chapter04.Entry_4_2_16


