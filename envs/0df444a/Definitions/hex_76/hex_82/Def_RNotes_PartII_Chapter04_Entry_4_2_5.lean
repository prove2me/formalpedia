-- Prove2me | Definitions.hex_76.hex_82.Def_RNotes_PartII_Chapter04_Entry_4_2_5
-- name    : RNotes_PartII_Chapter04_Entry_4_2_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:15:24.487478+00:00
-- url     : https://prove2.me/theorems/7682ebc6-1e51-511c-8301-d776d637dfc1
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_5
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 57 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_5 of the rnote repository at ff7e780a.

import Definitions.hex_fb.hex_3a.Def_RNotes_PartII_Chapter04_Entry_4_2_4
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib.Topology.Algebra.Module.Cardinality

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.5

The printed right side has both an initial `1` and a sum beginning at zero.
Under the source's negative-index convention, the zero summand is also one,
so the display is false.  The corrected sum begins at one.  Its homogeneous
form replaces `(lambda/a;q)_n*a^n` by a polynomial and remains meaningful at
`a=0`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_5

open RNotes
open Filter Topology

noncomputable section

abbrev chapterDomain := Entry_4_2_3.chapterDomain
abbrev DenominatorAdmissible := Chapter01.Entry_1_3_2.DenominatorAdmissible

/-- The parameter range printed by the source before denominator regularity
is taken into account. -/
def printedDomain (_a _lambda q : ℂ) : Prop := chapterDomain q

/-- The locus where the reciprocal parameter and every displayed denominator
have their ordinary meanings. -/
def literalDomain (a q : ℂ) : Prop := a ≠ 0 ∧ DenominatorAdmissible a q

/-- The polynomial continuation of `(lambda/a;q)_n*a^n`. -/
noncomputable def homogeneousPoch (a lambda q : ℂ) (n : ℕ) : ℂ :=
  Chapter01.Entry_1_3_2.scaledFinitePoch a (-lambda) q n

theorem literalPoch_mul_pow_eq_homogeneousPoch
    (a lambda q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (lambda / a) q n * a ^ n =
      homogeneousPoch a lambda q n := by
  simpa [homogeneousPoch] using
    Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      a (-lambda) q ha n

/-- Ramanujan's exponent `n^2`. -/
def leftExponent (n : ℕ) : ℕ := n ^ 2

/-- Ramanujan's exponent `2*n^2`. -/
def rightExponent (n : ℕ) : ℕ := 2 * n ^ 2

noncomputable def leftTerm (a lambda q : ℂ) (n : ℕ) : ℂ :=
  lambda ^ n * q ^ leftExponent n /
    (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (a * q) q n)

noncomputable def leftSeries (a lambda q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a lambda q n

noncomputable def rightTerm (a lambda q : ℂ) (n : ℕ) : ℂ :=
  homogeneousPoch a lambda q n *
      Entry_4_2_1.regularizedAlphaCore lambda q n * lambda ^ n *
      q ^ rightExponent n /
    (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (a * q) q n)

noncomputable def rightSeries (a lambda q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a lambda q n

noncomputable def prefactor (lambda q : ℂ) : ℂ :=
  qPochhammerInfinity (lambda * q) q

/-- The corrected identity in homogeneous form. -/
noncomputable def correctedStatement (a lambda q : ℂ) : Prop :=
  prefactor lambda q * leftSeries a lambda q = rightSeries a lambda q

/-- The source display after its negative-index zero summand is continued.
The extra initial one makes this statement false. -/
noncomputable def printedStatement (a lambda q : ℂ) : Prop :=
  prefactor lambda q * leftSeries a lambda q = 1 + rightSeries a lambda q

/-- The corrected source summand with index `n+1`, avoiding negative
q-Pochhammer indices. -/
noncomputable def literalTailTerm (a lambda q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (lambda / a) q (n + 1) *
      Upstream.finiteQPoch (lambda * q) q n *
      (1 - lambda * q ^ (2 * (n + 1))) * lambda ^ (n + 1) *
      a ^ (n + 1) * q ^ rightExponent (n + 1) /
    (Upstream.finiteQPoch q q (n + 1) *
      Upstream.finiteQPoch (a * q) q (n + 1))

noncomputable def literalTailSeries (a lambda q : ℂ) : ℂ :=
  ∑' n : ℕ, literalTailTerm a lambda q n

/-- The repaired source display, with the sum beginning at one. -/
noncomputable def literalCorrectedStatement (a lambda q : ℂ) : Prop :=
  prefactor lambda q * leftSeries a lambda q =
    1 + literalTailSeries a lambda q

theorem rightTerm_zero (a lambda q : ℂ) : rightTerm a lambda q 0 = 1 := by
  simp [rightTerm, homogeneousPoch, Entry_4_2_1.regularizedAlphaCore,
    rightExponent]

theorem literalTailTerm_eq_rightTerm (a lambda q : ℂ)
    (ha : a ≠ 0) (n : ℕ) :
    literalTailTerm a lambda q n = rightTerm a lambda q (n + 1) := by
  unfold literalTailTerm rightTerm
  rw [show Upstream.finiteQPoch (lambda / a) q (n + 1) *
          Upstream.finiteQPoch (lambda * q) q n *
          (1 - lambda * q ^ (2 * (n + 1))) * lambda ^ (n + 1) *
          a ^ (n + 1) =
        (Upstream.finiteQPoch (lambda / a) q (n + 1) * a ^ (n + 1)) *
          Upstream.finiteQPoch (lambda * q) q n *
          (1 - lambda * q ^ (2 * (n + 1))) * lambda ^ (n + 1) by ring,
    literalPoch_mul_pow_eq_homogeneousPoch a lambda q ha (n + 1),
    Entry_4_2_1.regularizedAlphaCore]
  ring

theorem literalTailSeries_eq_rightTail (a lambda q : ℂ) (ha : a ≠ 0) :
    literalTailSeries a lambda q =
      ∑' n : ℕ, rightTerm a lambda q (n + 1) := by
  exact tsum_congr (literalTailTerm_eq_rightTerm a lambda q ha)

theorem choose_add_triangular (n : ℕ) :
    Nat.choose n 2 + RNotesQseries.triangular n = leftExponent n := by
  unfold leftExponent RNotesQseries.triangular
  rw [RNotes.forward_triangular_eq_choose_add]
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  omega

theorem choose_add_entry423Exponent (n : ℕ) :
    Nat.choose n 2 + Entry_4_2_3.sourceExponent n = rightExponent n := by
  unfold rightExponent Entry_4_2_3.sourceExponent
    RNotesQseries.triangular
  rw [RNotes.forward_triangular_eq_choose_add]
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  omega

theorem entry423_homogeneous_zero (lambda q : ℂ) (n : ℕ) :
    Entry_4_2_3.homogeneousPoch lambda 0 q n =
      lambda ^ n * q ^ Nat.choose n 2 :=
  Entry_4_2_3.homogeneousPoch_zero lambda q n

theorem entry423_homogeneous_neg (a lambda q : ℂ) (n : ℕ) :
    Entry_4_2_3.homogeneousPoch lambda (-a) q n =
      (-1 : ℂ) ^ n * homogeneousPoch a lambda q n := by
  simp only [Entry_4_2_3.homogeneousPoch, homogeneousPoch]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Chapter01.Entry_1_3_2.scaledFinitePoch_succ,
        Chapter01.Entry_1_3_2.scaledFinitePoch_succ, ih, pow_succ]
      ring

theorem leftTerm_eq_entry423 (a lambda q : ℂ) (n : ℕ) :
    leftTerm a lambda q n =
      Entry_4_2_3.leftTerm lambda 0 (-a) q n := by
  unfold leftTerm Entry_4_2_3.leftTerm
  rw [entry423_homogeneous_zero,
    show q ^ leftExponent n =
        q ^ Nat.choose n 2 * q ^ RNotesQseries.triangular n by
      rw [← pow_add, choose_add_triangular]]
  simp only [neg_neg]
  ring

theorem rawRightTerm_eq_entry423 (a lambda q : ℂ) (n : ℕ) :
    (1 - lambda) * rightTerm a lambda q n =
      Entry_4_2_3.rightTerm lambda 0 (-a) q n := by
  have hcore :
      (1 - lambda) * Entry_4_2_1.regularizedAlphaCore lambda q n =
        Upstream.finiteQPoch lambda q n *
          (1 - lambda * q ^ (2 * n)) := by
    cases n with
    | zero => simp [Entry_4_2_1.regularizedAlphaCore]
    | succ n =>
        rw [Entry_4_2_1.regularizedAlphaCore]
        have hsplit := finiteQPoch_add lambda q 1 n
        simp only [Upstream.finiteQPoch] at hsplit ⊢
        rw [show n + 1 = 1 + n by omega, hsplit]
        simp
        ring
  unfold rightTerm Entry_4_2_3.rightTerm
  rw [show (1 - lambda) *
          (homogeneousPoch a lambda q n *
              Entry_4_2_1.regularizedAlphaCore lambda q n * lambda ^ n *
              q ^ rightExponent n /
            (Upstream.finiteQPoch q q n *
              Upstream.finiteQPoch (a * q) q n)) =
        homogeneousPoch a lambda q n *
            ((1 - lambda) *
              Entry_4_2_1.regularizedAlphaCore lambda q n) * lambda ^ n *
            q ^ rightExponent n /
          (Upstream.finiteQPoch q q n *
            Upstream.finiteQPoch (a * q) q n) by ring,
    hcore, entry423_homogeneous_zero, entry423_homogeneous_neg]
  simp only [neg_neg, neg_zero, zero_mul,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter, mul_one]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [show (-1 : ℂ) ^ n * Upstream.finiteQPoch lambda q n *
        (lambda ^ n * q ^ Nat.choose n 2) *
        ((-1 : ℂ) ^ n * homogeneousPoch a lambda q n) *
        (1 - lambda * q ^ (2 * n)) *
        q ^ Entry_4_2_3.sourceExponent n =
      ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
        (homogeneousPoch a lambda q n *
          (Upstream.finiteQPoch lambda q n *
            (1 - lambda * q ^ (2 * n))) * lambda ^ n) *
        (q ^ Nat.choose n 2 * q ^ Entry_4_2_3.sourceExponent n) by ring,
    hsign, ← pow_add, choose_add_entry423Exponent]
  ring

theorem leftSeries_eq_entry423 (a lambda q : ℂ) :
    leftSeries a lambda q = Entry_4_2_3.leftSeries lambda 0 (-a) q := by
  exact tsum_congr (leftTerm_eq_entry423 a lambda q)

theorem rawRightSeries_eq_entry423 (a lambda q : ℂ) :
    (1 - lambda) * rightSeries a lambda q =
      Entry_4_2_3.rightSeries lambda 0 (-a) q := by
  rw [rightSeries, ← tsum_mul_left]
  exact tsum_congr (rawRightTerm_eq_entry423 a lambda q)

theorem prefactor_shift (lambda q : ℂ) (hq : chapterDomain q) :
    (1 - lambda) * prefactor lambda q =
      Entry_4_2_3.prefactor lambda 0 q := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift lambda q hq 1
  simp [prefactor, Entry_4_2_3.prefactor,
    Upstream.finiteQPoch, qPochhammerInfinity, qPochhammerFactor] at hsplit ⊢
  exact hsplit.symm

theorem denominatorAdmissible_zero (q : ℂ) :
    Entry_4_2_3.DenominatorAdmissible 0 q := by
  intro n
  simp

theorem denominatorAdmissible_neg_iff (a q : ℂ) :
    Entry_4_2_3.DenominatorAdmissible (-a) q ↔
      DenominatorAdmissible a q := by
  simp [Entry_4_2_3.DenominatorAdmissible, DenominatorAdmissible]

theorem correctedIdentity_of_lambda_ne_one
    (a lambda q : ℂ) (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q) (hlambda : lambda ≠ 1) :
    correctedStatement a lambda q := by
  have hsource := Entry_4_2_3.statement_of_admissible
    lambda 0 (-a) q hq (denominatorAdmissible_zero q)
      ((denominatorAdmissible_neg_iff a q).2 ha)
  unfold Entry_4_2_3.statement at hsource
  rw [← prefactor_shift lambda q hq,
    ← leftSeries_eq_entry423 a lambda q,
    ← rawRightSeries_eq_entry423 a lambda q] at hsource
  unfold correctedStatement
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hlambda))
  calc
    (1 - lambda) * (prefactor lambda q * leftSeries a lambda q) =
        ((1 - lambda) * prefactor lambda q) * leftSeries a lambda q := by ring
    _ = (1 - lambda) * rightSeries a lambda q := hsource

theorem leftTerm_eq_coefficient (a lambda q : ℂ) (n : ℕ) :
    leftTerm a lambda q n =
      lambda ^ n * q ^ leftExponent n *
        Chapter01.Entry_1_3_2.denominatorCoefficient a q n := by
  unfold leftTerm Chapter01.Entry_1_3_2.denominatorCoefficient
  simp only [div_eq_mul_inv]

theorem rightTerm_eq_coefficient (a lambda q : ℂ) (n : ℕ) :
    rightTerm a lambda q n =
      homogeneousPoch a lambda q n *
        Entry_4_2_1.regularizedAlphaCore lambda q n * lambda ^ n *
        q ^ rightExponent n *
        Chapter01.Entry_1_3_2.denominatorCoefficient a q n := by
  unfold rightTerm Chapter01.Entry_1_3_2.denominatorCoefficient
  simp only [div_eq_mul_inv]

theorem norm_regularizedAlphaCore_le
    (lambda q : ℂ) (R : ℝ) (hR : 0 ≤ R) (hlambda : ‖lambda‖ ≤ R)
    (hq : chapterDomain q) (n : ℕ) :
    ‖Entry_4_2_1.regularizedAlphaCore lambda q n‖ ≤
      (1 + R) * (1 + R * ‖q‖) ^ n := by
  cases n with
  | zero =>
      simp [Entry_4_2_1.regularizedAlphaCore]
      positivity
  | succ n =>
      have hpoch := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
        q q lambda R hq hR hlambda n
      have hqpow : ‖q ^ (2 * (n + 1))‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖1 - lambda * q ^ (2 * (n + 1))‖ ≤ 1 + R := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖lambda * q ^ (2 * (n + 1))‖ := norm_sub_le _ _
          _ ≤ 1 + R := by
            rw [norm_one, norm_mul]
            have hmul := mul_le_mul hlambda hqpow
              (norm_nonneg _) hR
            linarith
      have hB1 : 1 ≤ 1 + R * ‖q‖ := by
        nlinarith [mul_nonneg hR (norm_nonneg q)]
      have hpow : (1 + R * ‖q‖) ^ n ≤
          (1 + R * ‖q‖) ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hB1
      rw [Entry_4_2_1.regularizedAlphaCore, norm_mul]
      calc
        _ ≤ (1 + R * ‖q‖) ^ n * (1 + R) :=
          mul_le_mul hpoch hfactor (norm_nonneg _) (by positivity)
        _ ≤ (1 + R) * (1 + R * ‖q‖) ^ (n + 1) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem leftTerm_summable (a lambda q : ℂ)
    (hq : chapterDomain q) (ha : DenominatorAdmissible a q) :
    Summable (leftTerm a lambda q) := by
  obtain ⟨C, hCpos, hC⟩ :=
    Chapter01.Entry_1_3_2.exists_denominatorCoefficient_norm_bound
      a q hq ha
  have hmajor : Summable (fun n : ℕ =>
      C * (‖lambda‖ ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square ‖lambda‖ q
      (norm_nonneg lambda) hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [leftTerm_eq_coefficient, norm_mul, norm_mul, norm_pow]
  calc
    ‖lambda‖ ^ n * ‖q ^ leftExponent n‖ *
          ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖ ≤
        C * (‖lambda‖ ^ n * ‖q ^ (n ^ 2)‖) := by
      unfold leftExponent
      have hnonneg : 0 ≤ ‖lambda‖ ^ n * ‖q ^ n ^ 2‖ := by positivity
      rw [show ‖lambda‖ ^ n * ‖q ^ n ^ 2‖ *
            ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖ =
          (‖lambda‖ ^ n * ‖q ^ n ^ 2‖) *
            ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖ by ring,
        show C * (‖lambda‖ ^ n * ‖q ^ n ^ 2‖) =
          (‖lambda‖ ^ n * ‖q ^ n ^ 2‖) * C by ring]
      exact mul_le_mul_of_nonneg_left (hC n) hnonneg

theorem rightTerm_summable (a lambda q : ℂ)
    (hq : chapterDomain q) (ha : DenominatorAdmissible a q) :
    Summable (rightTerm a lambda q) := by
  obtain ⟨C, hCpos, hC⟩ :=
    Chapter01.Entry_1_3_2.exists_denominatorCoefficient_norm_bound
      a q hq ha
  let A : ℝ := ‖a‖ + ‖lambda‖
  let B : ℝ := 1 + ‖lambda‖ * ‖q‖
  let K : ℝ := A * B * ‖lambda‖
  let D : ℝ := C * (1 + ‖lambda‖)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (2 * n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_doubleSquare K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hhom := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
    a (-lambda) q hq n
  have hhom' : ‖homogeneousPoch a lambda q n‖ ≤ A ^ n := by
    simpa [homogeneousPoch, A] using hhom
  have hcore := norm_regularizedAlphaCore_le lambda q ‖lambda‖
    (norm_nonneg lambda) le_rfl hq n
  rw [rightTerm_eq_coefficient]
  simp only [norm_mul, norm_pow]
  have hcoeff :
      ‖homogeneousPoch a lambda q n‖ *
            ‖Entry_4_2_1.regularizedAlphaCore lambda q n‖ * ‖lambda‖ ^ n *
            ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖ ≤
        D * K ^ n := by
    calc
      _ ≤ A ^ n * ((1 + ‖lambda‖) * B ^ n) * ‖lambda‖ ^ n * C := by
        gcongr
        exact hC n
      _ = D * K ^ n := by
        dsimp [D, K, B]
        rw [mul_pow, mul_pow]
        ring
  calc
    ‖homogeneousPoch a lambda q n‖ *
          ‖Entry_4_2_1.regularizedAlphaCore lambda q n‖ * ‖lambda‖ ^ n *
          ‖q‖ ^ rightExponent n *
          ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖ =
        (‖homogeneousPoch a lambda q n‖ *
          ‖Entry_4_2_1.regularizedAlphaCore lambda q n‖ * ‖lambda‖ ^ n *
          ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖) *
          ‖q‖ ^ (2 * n ^ 2) := by unfold rightExponent; ring
    _ ≤ (D * K ^ n) * ‖q‖ ^ (2 * n ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = D * (K ^ n * ‖q‖ ^ (2 * n ^ 2)) := by ring

theorem rightSeries_eq_one_add_tail (a lambda q : ℂ)
    (hq : chapterDomain q) (ha : DenominatorAdmissible a q) :
    rightSeries a lambda q = 1 + ∑' n : ℕ, rightTerm a lambda q (n + 1) := by
  have hsplit := (rightTerm_summable a lambda q hq ha).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  unfold rightSeries
  simpa [rightTerm_zero] using hsplit.symm

theorem correctedStatement_iff_literalCorrectedStatement
    (a lambda q : ℂ) (hq : chapterDomain q)
    (hden : DenominatorAdmissible a q) (ha : a ≠ 0) :
    correctedStatement a lambda q ↔ literalCorrectedStatement a lambda q := by
  rw [correctedStatement, literalCorrectedStatement,
    rightSeries_eq_one_add_tail a lambda q hq hden,
    literalTailSeries_eq_rightTail a lambda q ha]

theorem continuous_leftSeries_parameter
    (a q : ℂ) (hq : chapterDomain q) (ha : DenominatorAdmissible a q) :
    Continuous (fun lambda : ℂ => leftSeries a lambda q) := by
  rw [continuous_iff_continuousAt]
  intro lambda
  let R : ℝ := ‖lambda‖ + 1
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hlambdaClosed : lambda ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]
    linarith
  obtain ⟨C, hCpos, hC⟩ :=
    Chapter01.Entry_1_3_2.exists_denominatorCoefficient_norm_bound
      a q hq ha
  have hmajor : Summable (fun n : ℕ =>
      C * (R ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square R q hR0 hq).mul_left C
  have hcontinuous : ContinuousOn
      (fun z : ℂ => ∑' n : ℕ, leftTerm a z q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold leftTerm
      fun_prop
    · exact hmajor
    · intro n z hz
      have hzR : ‖z‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hzpow : ‖z‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg z) hzR n
      rw [leftTerm_eq_coefficient, norm_mul, norm_mul, norm_pow]
      calc
        ‖z‖ ^ n * ‖q ^ leftExponent n‖ *
              ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖ ≤
            R ^ n * ‖q ^ (n ^ 2)‖ * C := by
          unfold leftExponent
          gcongr
          exact hC n
        _ = C * (R ^ n * ‖q ^ (n ^ 2)‖) := by ring
  have hlambdaOpen : lambda ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcontinuous.continuousAt
    (Metric.closedBall_mem_nhds_of_mem hlambdaOpen)

theorem continuous_rightSeries_parameter
    (a q : ℂ) (hq : chapterDomain q) (ha : DenominatorAdmissible a q) :
    Continuous (fun lambda : ℂ => rightSeries a lambda q) := by
  rw [continuous_iff_continuousAt]
  intro lambda
  let R : ℝ := ‖lambda‖ + 1
  let A : ℝ := ‖a‖ + R
  let B : ℝ := 1 + R * ‖q‖
  let K : ℝ := A * B * R
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hlambdaClosed : lambda ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]
    linarith
  obtain ⟨C, hCpos, hC⟩ :=
    Chapter01.Entry_1_3_2.exists_denominatorCoefficient_norm_bound
      a q hq ha
  let D : ℝ := C * (1 + R)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (2 * n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_doubleSquare K q hK0 hq).mul_left D
  have hcontinuous : ContinuousOn
      (fun z : ℂ => ∑' n : ℕ, rightTerm a z q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      cases n with
      | zero =>
          simp [rightTerm, homogeneousPoch,
            Chapter01.Entry_1_3_2.scaledFinitePoch,
            Entry_4_2_1.regularizedAlphaCore, rightExponent]
          fun_prop
      | succ n =>
          unfold rightTerm homogeneousPoch
            Chapter01.Entry_1_3_2.scaledFinitePoch
          simp only [Entry_4_2_1.regularizedAlphaCore]
          fun_prop
    · exact hmajor
    · intro n z hz
      have hzR : ‖z‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hhom := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        a (-z) q hq n
      have hhom' : ‖homogeneousPoch a z q n‖ ≤ A ^ n := by
        have hsum : ‖a‖ + ‖-z‖ ≤ ‖a‖ + R := by
          simpa using add_le_add_left hzR ‖a‖
        calc
          _ ≤ (‖a‖ + ‖-z‖) ^ n := by
            simpa [homogeneousPoch] using hhom
          _ ≤ (‖a‖ + R) ^ n :=
            pow_le_pow_left₀ (by positivity) hsum n
          _ = A ^ n := rfl
      have hcore := norm_regularizedAlphaCore_le z q R hR0 hzR hq n
      have hzpow : ‖z‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg z) hzR n
      rw [rightTerm_eq_coefficient]
      simp only [norm_mul, norm_pow]
      have hcoeff :
          ‖homogeneousPoch a z q n‖ *
                ‖Entry_4_2_1.regularizedAlphaCore z q n‖ * ‖z‖ ^ n *
                ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖ ≤
            D * K ^ n := by
        calc
          _ ≤ A ^ n * ((1 + R) * B ^ n) * R ^ n * C := by
            gcongr
            exact hC n
          _ = D * K ^ n := by
            dsimp [D, K, B]
            rw [mul_pow, mul_pow]
            ring
      calc
        ‖homogeneousPoch a z q n‖ *
              ‖Entry_4_2_1.regularizedAlphaCore z q n‖ * ‖z‖ ^ n *
              ‖q‖ ^ rightExponent n *
              ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖ =
            (‖homogeneousPoch a z q n‖ *
              ‖Entry_4_2_1.regularizedAlphaCore z q n‖ * ‖z‖ ^ n *
              ‖Chapter01.Entry_1_3_2.denominatorCoefficient a q n‖) *
              ‖q‖ ^ (2 * n ^ 2) := by unfold rightExponent; ring
        _ ≤ (D * K ^ n) * ‖q‖ ^ (2 * n ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = D * (K ^ n * ‖q‖ ^ (2 * n ^ 2)) := by ring
  have hlambdaOpen : lambda ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcontinuous.continuousAt
    (Metric.closedBall_mem_nhds_of_mem hlambdaOpen)

def exceptionalParameters : Set ℂ := {1}

theorem exceptionalParameters_countable : exceptionalParameters.Countable := by
  simp [exceptionalParameters]

theorem regularParameters_dense : Dense exceptionalParametersᶜ :=
  exceptionalParameters_countable.dense_compl ℂ

/-- The corrected identity, including the removable parameter values
`a=0` and `lambda=1`. -/
theorem correctedIdentity
    (a lambda q : ℂ) (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q) :
    correctedStatement a lambda q := by
  let f : ℂ → ℂ := fun z => prefactor z q * leftSeries a z q
  let g : ℂ → ℂ := fun z => rightSeries a z q
  have hf : Continuous f :=
    (Entry_4_2_1.continuous_aqPochhammerInfinity q hq).mul
      (continuous_leftSeries_parameter a q hq ha)
  have hg : Continuous g := continuous_rightSeries_parameter a q hq ha
  have hd := (regularParameters_dense).denseRange_val
  have heq : f = g := by
    apply hd.equalizer hf hg
    funext z
    exact correctedIdentity_of_lambda_ne_one a z q hq ha
      (by
        intro hz
        exact z.property (by simp [exceptionalParameters, hz]))
  unfold correctedStatement
  exact congrFun heq lambda

theorem leftTerm_q_zero_succ (a lambda : ℂ) (n : ℕ) :
    leftTerm a lambda 0 (n + 1) = 0 := by
  have hexponent : leftExponent (n + 1) ≠ 0 := by
    unfold leftExponent
    positivity
  simp [leftTerm, hexponent]

theorem rightTerm_q_zero_succ (a lambda : ℂ) (n : ℕ) :
    rightTerm a lambda 0 (n + 1) = 0 := by
  have hexponent : rightExponent (n + 1) ≠ 0 := by
    unfold rightExponent
    positivity
  simp [rightTerm, hexponent]

@[simp] theorem leftSeries_q_zero (a lambda : ℂ) :
    leftSeries a lambda 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm, leftExponent]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a lambda n

@[simp] theorem rightSeries_q_zero (a lambda : ℂ) :
    rightSeries a lambda 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · exact rightTerm_zero a lambda 0
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact rightTerm_q_zero_succ a lambda n

@[simp] theorem prefactor_q_zero (lambda : ℂ) : prefactor lambda 0 = 1 := by
  simp [prefactor]

theorem printedDomain_allows_reciprocal_zero :
    ∃ a lambda q : ℂ,
      printedDomain a lambda q ∧ ¬literalDomain a q := by
  refine ⟨0, 0, 0, ?_, ?_⟩
  · norm_num [printedDomain, Entry_4_2_3.chapterDomain]
  · simp [literalDomain]

theorem printedDomain_not_denominatorAdmissible :
    ∃ a lambda q : ℂ,
      printedDomain a lambda q ∧ a ≠ 0 ∧
        ¬DenominatorAdmissible a q := by
  refine ⟨2, 0, (1 / 2 : ℂ), ?_, by norm_num, ?_⟩
  · norm_num [printedDomain, Entry_4_2_3.chapterDomain, Complex.norm_real]
  · intro hden
    have hbad := hden 1
    norm_num [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible,
      RNotes.Upstream.finiteQPoch] at hbad

theorem printedDomain_failures :
    (∃ a lambda q : ℂ,
        printedDomain a lambda q ∧ ¬literalDomain a q) ∧
      (∃ a lambda q : ℂ,
        printedDomain a lambda q ∧ a ≠ 0 ∧
          ¬DenominatorAdmissible a q) := by
  exact ⟨printedDomain_allows_reciprocal_zero,
    printedDomain_not_denominatorAdmissible⟩

/-- The printed lower limit double-counts the zero summand even on an
ordinary denominator-regular parameter point. -/
theorem printedStatement_false :
    printedDomain 1 0 0 ∧ literalDomain 1 0 ∧
      ¬printedStatement 1 0 0 := by
  constructor
  · norm_num [printedDomain, Entry_4_2_3.chapterDomain]
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro n
    simp only [one_mul]
    rw [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
    exact one_ne_zero
  · simp [printedStatement]

/-- Entry 4.2.5 with the zero summand counted once, on the homogeneous
continuation at `a=0` and away from genuine denominator poles. -/
theorem identity (a lambda q : ℂ) (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q) :
    correctedStatement a lambda q :=
  correctedIdentity a lambda q hq ha

theorem literalCorrectedIdentity
    (a lambda q : ℂ) (hq : chapterDomain q)
    (hden : DenominatorAdmissible a q) (ha : a ≠ 0) :
    literalCorrectedStatement a lambda q := by
  exact (correctedStatement_iff_literalCorrectedStatement
    a lambda q hq hden ha).mp (identity a lambda q hq hden)

end

end RNotes.PartII.Chapter04.Entry_4_2_5


