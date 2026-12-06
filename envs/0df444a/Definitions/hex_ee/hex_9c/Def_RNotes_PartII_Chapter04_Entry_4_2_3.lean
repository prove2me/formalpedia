-- Prove2me | Definitions.hex_ee.hex_9c.Def_RNotes_PartII_Chapter04_Entry_4_2_3
-- name    : RNotes_PartII_Chapter04_Entry_4_2_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:20:10.21795+00:00
-- url     : https://prove2.me/theorems/ee9c9ec3-65e5-5f23-b2fa-999a67af31b4
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_3
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 47 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_3 of the rnote repository at 10f18208.

import Definitions.hex_69.hex_09.Def_RNotes_PartII_Chapter04_Entry_4_2_2
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.3

The source combines the reciprocal factors `(-a*q/b;q)_n` and
`(-a*q/c;q)_n` with `b^n` and `c^n`.  Their homogeneous polynomial forms
give the intended values at `b=0` and `c=0`; the remaining finite and
infinite q-product denominators require explicit nonvanishing hypotheses.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_3

open RNotes
open Filter Topology

noncomputable section

/-- The chapter convention. -/
def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- The parameter range printed by the source before quotient regularity is
taken into account. -/
def printedDomain (_a _b _c q : ℂ) : Prop := chapterDomain q

/-- The denominator condition for the parameter `x` in `(-x*q;q)_n`. -/
def DenominatorAdmissible (x q : ℂ) : Prop :=
  Chapter01.Entry_1_3_2.DenominatorAdmissible (-x) q

/-- The locus where every reciprocal parameter and displayed denominator has
its ordinary quotient meaning. -/
def literalDomain (b c q : ℂ) : Prop :=
  b ≠ 0 ∧ c ≠ 0 ∧
    DenominatorAdmissible b q ∧ DenominatorAdmissible c q

/-- The homogeneous continuation of `(-A/x;q)_n*x^n`. -/
noncomputable def homogeneousPoch (A x q : ℂ) (n : ℕ) : ℂ :=
  Chapter01.Entry_1_3_2.scaledFinitePoch x A q n

theorem literalPoch_mul_pow_eq_homogeneousPoch
    (A x q : ℂ) (hx : x ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (-A / x) q n * x ^ n =
      homogeneousPoch A x q n := by
  simpa [homogeneousPoch] using
    Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch x A q hx n

theorem homogeneousPoch_zero (A q : ℂ) (n : ℕ) :
    homogeneousPoch A 0 q n = A ^ n * q ^ Nat.choose n 2 := by
  induction n with
  | zero => simp [homogeneousPoch]
  | succ n ih =>
      rw [homogeneousPoch, Chapter01.Entry_1_3_2.scaledFinitePoch_succ,
        ← homogeneousPoch, ih, RNotes.choose_two_succ, pow_succ, pow_add]
      ring

theorem homogeneousPoch_aq_zero (a q : ℂ) (n : ℕ) :
    homogeneousPoch (a * q) 0 q n =
      a ^ n * q ^ RNotesQseries.triangular n := by
  rw [homogeneousPoch_zero, mul_pow,
    RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add, pow_add]
  ring

/-- Ramanujan's exponent `n(3n+1)/2`, represented without division. -/
def sourceExponent (n : ℕ) : ℕ :=
  Nat.choose n 2 + 2 * RNotesQseries.triangular n

theorem sourceExponent_eq_printed (n : ℕ) :
    sourceExponent n = n * (3 * n + 1) / 2 := by
  have heven : 2 ∣ n * (3 * n + 1) := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · rw [hk]
      exact ⟨k * (3 * (2 * k) + 1), by ring⟩
    · rw [hk]
      exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  have hprinted :
      2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) :=
    Nat.mul_div_cancel' heven
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  unfold sourceExponent
  rw [RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add]
  nlinarith

theorem sourceExponent_add_two_triangular (n : ℕ) :
    sourceExponent n + 2 * RNotesQseries.triangular n =
      Entry_4_2_2.sourceExponent n := by
  unfold sourceExponent Entry_4_2_2.sourceExponent
    Entry_4_2_2.Entry421.sourceMiddleExponent
    Entry_4_2_1.sourceMiddleExponent RNotesQseries.triangular
  rw [RNotes.forward_triangular_eq_choose_add]
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  nlinarith

noncomputable def leftTerm (A b c q : ℂ) (n : ℕ) : ℂ :=
  homogeneousPoch A b q n * q ^ RNotesQseries.triangular n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-c * q) q n)

noncomputable def leftSeries (A b c q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm A b c q n

noncomputable def prefactor (A b q : ℂ) : ℂ :=
  qPochhammerInfinity A q / qPochhammerInfinity (-b * q) q

noncomputable def rightTerm (A b c q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch A q n *
      homogeneousPoch A b q n * homogeneousPoch A c q n *
      (1 - A * q ^ (2 * n)) * q ^ sourceExponent n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-b * q) q n *
      Upstream.finiteQPoch (-c * q) q n)

noncomputable def rightSeries (A b c q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm A b c q n

/-- The homogeneous continuation of the source identity. -/
noncomputable def statement (A b c q : ℂ) : Prop :=
  prefactor A b q * leftSeries A b c q = rightSeries A b c q

/-- The source display, whose first q-Pochhammer parameter is `a*q`. -/
noncomputable def sourceStatement (a b c q : ℂ) : Prop :=
  statement (a * q) b c q

/-- The left summand in the source's literal reciprocal notation. -/
noncomputable def literalLeftTerm (A b c q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-A / b) q n * b ^ n *
      q ^ RNotesQseries.triangular n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-c * q) q n)

/-- The right summand in the source's literal reciprocal notation. -/
noncomputable def literalRightTerm (A b c q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch A q n *
      Upstream.finiteQPoch (-A / b) q n *
      Upstream.finiteQPoch (-A / c) q n *
      (1 - A * q ^ (2 * n)) * b ^ n * c ^ n *
      q ^ sourceExponent n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-b * q) q n *
      Upstream.finiteQPoch (-c * q) q n)

noncomputable def literalLeftSeries (A b c q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm A b c q n

noncomputable def literalRightSeries (A b c q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm A b c q n

/-- The source display read with ordinary reciprocal parameters. -/
noncomputable def literalStatement (A b c q : ℂ) : Prop :=
  prefactor A b q * literalLeftSeries A b c q =
    literalRightSeries A b c q

theorem literalLeftTerm_eq_leftTerm (A b c q : ℂ)
    (hb : b ≠ 0) (n : ℕ) :
    literalLeftTerm A b c q n = leftTerm A b c q n := by
  unfold literalLeftTerm leftTerm
  rw [literalPoch_mul_pow_eq_homogeneousPoch A b q hb n]

theorem literalRightTerm_eq_rightTerm (A b c q : ℂ)
    (hb : b ≠ 0) (hc : c ≠ 0) (n : ℕ) :
    literalRightTerm A b c q n = rightTerm A b c q n := by
  unfold literalRightTerm rightTerm
  rw [← literalPoch_mul_pow_eq_homogeneousPoch A b q hb n,
    ← literalPoch_mul_pow_eq_homogeneousPoch A c q hc n]
  ring

theorem literalLeftSeries_eq_leftSeries (A b c q : ℂ) (hb : b ≠ 0) :
    literalLeftSeries A b c q = leftSeries A b c q := by
  exact tsum_congr (literalLeftTerm_eq_leftTerm A b c q hb)

theorem literalRightSeries_eq_rightSeries (A b c q : ℂ)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    literalRightSeries A b c q = rightSeries A b c q := by
  exact tsum_congr (literalRightTerm_eq_rightTerm A b c q hb hc)

theorem statement_iff_literalStatement (A b c q : ℂ)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    statement A b c q ↔ literalStatement A b c q := by
  rw [statement, literalStatement,
    literalLeftSeries_eq_leftSeries A b c q hb,
    literalRightSeries_eq_rightSeries A b c q hb hc]

theorem leftTerm_zero_zero_eq_entry_4_2_2 (a q : ℂ) (n : ℕ) :
    leftTerm (a * q) 0 0 q n = Entry_4_2_2.leftTerm a q n := by
  unfold leftTerm Entry_4_2_2.leftTerm
  rw [homogeneousPoch_aq_zero]
  simp only [neg_zero, zero_mul,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter, mul_one]
  have htri :
      2 * RNotesQseries.triangular n = n ^ 2 + n := by
    rw [RNotesQseries.two_mul_triangular]
    ring
  rw [show a ^ n * q ^ RNotesQseries.triangular n *
          q ^ RNotesQseries.triangular n /
          Upstream.finiteQPoch q q n =
        a ^ n *
          (q ^ RNotesQseries.triangular n *
            q ^ RNotesQseries.triangular n) /
          Upstream.finiteQPoch q q n by ring,
    ← pow_add, show RNotesQseries.triangular n +
      RNotesQseries.triangular n =
        2 * RNotesQseries.triangular n by omega,
    htri]

theorem rightTerm_zero_zero_eq_entry_4_2_2 (a q : ℂ) (n : ℕ) :
    rightTerm (a * q) 0 0 q n = Entry_4_2_2.rightTerm a q n := by
  unfold rightTerm Entry_4_2_2.rightTerm
  rw [homogeneousPoch_aq_zero]
  simp only [neg_zero, zero_mul,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter, mul_one]
  have hfactor :
      (a * q) * q ^ (2 * n) = a * q ^ (2 * n + 1) := by
    rw [pow_succ']
    ring
  have hweight :
      (a ^ n * q ^ RNotesQseries.triangular n) *
          (a ^ n * q ^ RNotesQseries.triangular n) *
          q ^ sourceExponent n =
        a ^ (2 * n) * q ^ Entry_4_2_2.sourceExponent n := by
    rw [show (a ^ n * q ^ RNotesQseries.triangular n) *
          (a ^ n * q ^ RNotesQseries.triangular n) *
          q ^ sourceExponent n =
        (a ^ n * a ^ n) *
          (q ^ RNotesQseries.triangular n *
            q ^ RNotesQseries.triangular n *
            q ^ sourceExponent n) by ring,
      ← pow_add, ← pow_add, ← pow_add]
    rw [show n + n = 2 * n by omega]
    congr 2
    rw [← sourceExponent_add_two_triangular]
    omega
  rw [hfactor]
  calc
    _ = (-1 : ℂ) ^ n * Upstream.finiteQPoch (a * q) q n *
          (1 - a * q ^ (2 * n + 1)) *
          ((a ^ n * q ^ RNotesQseries.triangular n) *
            (a ^ n * q ^ RNotesQseries.triangular n) *
            q ^ sourceExponent n) /
        Upstream.finiteQPoch q q n := by ring
    _ = _ := by rw [hweight]; ring

theorem leftSeries_zero_zero_eq_entry_4_2_2 (a q : ℂ) :
    leftSeries (a * q) 0 0 q = Entry_4_2_2.leftSeries a q := by
  exact tsum_congr (leftTerm_zero_zero_eq_entry_4_2_2 a q)

theorem rightSeries_zero_zero_eq_entry_4_2_2 (a q : ℂ) :
    rightSeries (a * q) 0 0 q = Entry_4_2_2.rightSeries a q := by
  exact tsum_congr (rightTerm_zero_zero_eq_entry_4_2_2 a q)

theorem prefactor_zero_eq_entry_4_2_2 (a q : ℂ) :
    prefactor (a * q) 0 q = qPochhammerInfinity (a * q) q := by
  simp [prefactor, qPochhammerInfinity, qPochhammerFactor]

theorem statement_zero_zero_iff_entry_4_2_2 (a q : ℂ) :
    statement (a * q) 0 0 q ↔ Entry_4_2_2.statement a q := by
  rw [statement, Entry_4_2_2.statement,
    prefactor_zero_eq_entry_4_2_2,
    leftSeries_zero_zero_eq_entry_4_2_2,
    rightSeries_zero_zero_eq_entry_4_2_2]

theorem literalLeftTerm_one_zero (A c q : ℂ) :
    literalLeftTerm A 0 c q 1 = 0 := by
  simp [literalLeftTerm]

theorem leftTerm_one_zero (A c q : ℂ) :
    leftTerm A 0 c q 1 =
      A * q /
        ((1 - q) * (1 + c * q)) := by
  simp [leftTerm, homogeneousPoch,
    Chapter01.Entry_1_3_2.scaledFinitePoch,
    RNotesQseries.triangular]

theorem printedDomain_allows_reciprocal_zero :
    ∃ a b c q : ℂ,
      printedDomain a b c q ∧ ¬literalDomain b c q := by
  refine ⟨0, 0, 0, 0, ?_, ?_⟩
  · norm_num [printedDomain, chapterDomain]
  · simp [literalDomain]

theorem printedDomain_not_denominatorAdmissible :
    ∃ a b c q : ℂ,
      printedDomain a b c q ∧ b ≠ 0 ∧ c ≠ 0 ∧
        ¬DenominatorAdmissible b q := by
  refine ⟨0, -2, 1, (1 / 2 : ℂ), ?_, by norm_num, by norm_num, ?_⟩
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · intro hden
    have hbad := hden 1
    norm_num [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible,
      RNotes.Upstream.finiteQPoch] at hbad

theorem literal_zero_differs_from_homogeneous_continuation :
    chapterDomain (1 / 2 : ℂ) ∧
      literalLeftTerm 1 0 0 (1 / 2 : ℂ) 1 ≠
        leftTerm 1 0 0 (1 / 2 : ℂ) 1 := by
  constructor
  · norm_num [chapterDomain, Complex.norm_real]
  · rw [literalLeftTerm_one_zero, leftTerm_one_zero]
    norm_num

theorem printedDomain_failures :
    (∃ a b c q : ℂ,
        printedDomain a b c q ∧ ¬literalDomain b c q) ∧
      (∃ a b c q : ℂ,
        printedDomain a b c q ∧ b ≠ 0 ∧ c ≠ 0 ∧
          ¬DenominatorAdmissible b q) := by
  exact ⟨printedDomain_allows_reciprocal_zero,
    printedDomain_not_denominatorAdmissible⟩

theorem leftTerm_eq_coefficient
    (A b c q : ℂ) (n : ℕ) :
    leftTerm A b c q n =
      homogeneousPoch A b q n *
        q ^ RNotesQseries.triangular n *
        Chapter01.Entry_1_3_2.denominatorCoefficient (-c) q n := by
  unfold leftTerm homogeneousPoch
    Chapter01.Entry_1_3_2.denominatorCoefficient
  simp only [div_eq_mul_inv]

theorem leftTerm_summable (A b c q : ℂ)
    (hq : chapterDomain q) (hc : DenominatorAdmissible c q) :
    Summable (leftTerm A b c q) := by
  obtain ⟨C, hCpos, hC⟩ :=
    Chapter01.Entry_1_3_2.exists_denominatorCoefficient_norm_bound
      (-c) q hq hc
  let K : ℝ := ‖b‖ + ‖A‖
  let z : ℂ := (K : ℂ) * q
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor :
      Summable (fun n : ℕ => C * ‖thetaNatTerm z q n‖) :=
    (summable_thetaNatTerm z q hq).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hH :=
    Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general b A q hq n
  have htheta :
      K ^ n * ‖q ^ RNotesQseries.triangular n‖ =
        ‖thetaNatTerm z q n‖ := by
    dsimp [z]
    simp only [thetaNatTerm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hK0,
      RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add, pow_add]
    rw [mul_pow]
    ring
  rw [leftTerm_eq_coefficient, norm_mul, norm_mul]
  calc
    ‖homogeneousPoch A b q n‖ *
          ‖q ^ RNotesQseries.triangular n‖ *
          ‖Chapter01.Entry_1_3_2.denominatorCoefficient (-c) q n‖ ≤
        (K ^ n * ‖q ^ RNotesQseries.triangular n‖) * C := by
      gcongr
      · simpa [homogeneousPoch, K, add_comm] using hH
      · exact hC n
    _ = C * ‖thetaNatTerm z q n‖ := by
      rw [htheta]
      ring

noncomputable def tripleDenominatorCoefficient
    (b c q : ℂ) (n : ℕ) : ℂ :=
  (Upstream.finiteQPoch q q n *
    Upstream.finiteQPoch (-b * q) q n *
    Upstream.finiteQPoch (-c * q) q n)⁻¹

theorem exists_tripleDenominatorCoefficient_norm_bound
    (b c q : ℂ) (hq : chapterDomain q)
    (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖tripleDenominatorCoefficient b c q n‖ ≤ C := by
  have hb' : ∀ n : ℕ,
      Upstream.finiteQPoch (-b * q) q n ≠ 0 := by
    simpa [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hb
  have hc' : ∀ n : ℕ,
      Upstream.finiteQPoch (-c * q) q n ≠ 0 := by
    simpa [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hc
  have hbInf : qPochhammerInfinity (-b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-b * q) q hq hb'
  have hcInf : qPochhammerInfinity (-c * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-c * q) q hq hc'
  have ht :
      Tendsto (tripleDenominatorCoefficient b c q) atTop
        (𝓝
          (qPochhammerInfinity q q *
            qPochhammerInfinity (-b * q) q *
            qPochhammerInfinity (-c * q) q)⁻¹) := by
    apply
      (((tendsto_finiteQPoch_atTop q q hq).mul
        (tendsto_finiteQPoch_atTop (-b * q) q hq)).mul
        (tendsto_finiteQPoch_atTop (-c * q) q hq)).inv₀
    exact mul_ne_zero
      (mul_ne_zero (eulerPochhammerInfinity_ne_zero q hq) hbInf) hcInf
  obtain ⟨C, hCpos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (tripleDenominatorCoefficient b c q) ht).exists_pos_norm_le
  exact ⟨C, hCpos, fun n => hC _ ⟨n, rfl⟩⟩

theorem sourceWeight_eq_theta (z q : ℂ) (n : ℕ) :
    z ^ n * q ^ sourceExponent n =
      thetaNatTerm (z * q ^ 2) (q ^ 3) n := by
  have hexponent :
      sourceExponent n = 2 * n + 3 * Nat.choose n 2 := by
    unfold sourceExponent RNotesQseries.triangular
    rw [RNotes.forward_triangular_eq_choose_add]
    omega
  simp [thetaNatTerm, hexponent, mul_pow, pow_mul, pow_add]
  ring

theorem rightTerm_eq_coefficient
    (A b c q : ℂ) (n : ℕ) :
    rightTerm A b c q n =
      (-1 : ℂ) ^ n * Upstream.finiteQPoch A q n *
        homogeneousPoch A b q n * homogeneousPoch A c q n *
        (1 - A * q ^ (2 * n)) * q ^ sourceExponent n *
        tripleDenominatorCoefficient b c q n := by
  unfold rightTerm tripleDenominatorCoefficient
  simp only [div_eq_mul_inv]

theorem rightTerm_summable (A b c q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    Summable (rightTerm A b c q) := by
  obtain ⟨CA, hCA⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound A q hq
  obtain ⟨CD, hCDpos, hCD⟩ :=
    exists_tripleDenominatorCoefficient_norm_bound b c q hq hb hc
  let B : ℝ := ‖b‖ + ‖A‖
  let C : ℝ := ‖c‖ + ‖A‖
  let K : ℝ := B * C
  let D : ℝ := CA * (1 + ‖A‖) * CD
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hK0 : 0 ≤ K := mul_nonneg hB0 hC0
  have hCA0 : 0 ≤ CA :=
    (norm_nonneg (Upstream.finiteQPoch A q 0)).trans (hCA 0)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let z : ℂ := (K : ℂ) * q ^ 2
  have hmajor :
      Summable (fun n : ℕ => D * ‖thetaNatTerm z (q ^ 3) n‖) :=
    (summable_thetaNatTerm z (q ^ 3) hq3).norm.mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hHb :=
    Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general b A q hq n
  have hHc :=
    Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general c A q hq n
  have hH :
      ‖homogeneousPoch A b q n‖ * ‖homogeneousPoch A c q n‖ ≤
        K ^ n := by
    calc
      _ ≤ B ^ n * C ^ n := by
        gcongr
        · simpa [homogeneousPoch, B, add_comm] using hHb
        · simpa [homogeneousPoch, C, add_comm] using hHc
      _ = K ^ n := by
        dsimp [K]
        rw [mul_pow]
  have hqpow : ‖q ^ (2 * n)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hfactor : ‖1 - A * q ^ (2 * n)‖ ≤ 1 + ‖A‖ := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖A * q ^ (2 * n)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖A‖ := by
        rw [norm_one, norm_mul]
        have hmul := mul_le_of_le_one_right (norm_nonneg A) hqpow
        linarith
  have htheta :
      K ^ n * ‖q ^ sourceExponent n‖ =
        ‖thetaNatTerm z (q ^ 3) n‖ := by
    have h := congrArg norm (sourceWeight_eq_theta (K : ℂ) q n)
    simpa [z, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hK0] using h
  rw [norm_pow] at htheta
  rw [rightTerm_eq_coefficient]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  calc
    1 * ‖Upstream.finiteQPoch A q n‖ *
          ‖homogeneousPoch A b q n‖ *
          ‖homogeneousPoch A c q n‖ *
          ‖1 - A * q ^ (2 * n)‖ * ‖q‖ ^ sourceExponent n *
          ‖tripleDenominatorCoefficient b c q n‖ ≤
        CA * (K ^ n) * (1 + ‖A‖) *
          ‖q‖ ^ sourceExponent n * CD := by
      rw [show 1 * ‖Upstream.finiteQPoch A q n‖ *
          ‖homogeneousPoch A b q n‖ * ‖homogeneousPoch A c q n‖ *
          ‖1 - A * q ^ (2 * n)‖ * ‖q‖ ^ sourceExponent n *
          ‖tripleDenominatorCoefficient b c q n‖ =
        ‖Upstream.finiteQPoch A q n‖ *
          (‖homogeneousPoch A b q n‖ * ‖homogeneousPoch A c q n‖) *
          ‖1 - A * q ^ (2 * n)‖ * ‖q‖ ^ sourceExponent n *
          ‖tripleDenominatorCoefficient b c q n‖ by ring]
      gcongr
      · exact hCA n
      · exact hCD n
    _ = D * ‖thetaNatTerm z (q ^ 3) n‖ := by
      rw [← htheta]
      dsimp [D]
      ring

end

end RNotes.PartII.Chapter04.Entry_4_2_3


