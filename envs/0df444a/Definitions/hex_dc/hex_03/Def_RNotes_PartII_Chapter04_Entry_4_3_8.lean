-- Prove2me | Definitions.hex_dc.hex_03.Def_RNotes_PartII_Chapter04_Entry_4_3_8
-- name    : RNotes_PartII_Chapter04_Entry_4_3_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:27:22.522821+00:00
-- url     : https://prove2.me/theorems/dc039c16-68eb-548f-8296-8d5260653d1d
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_8
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 44 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_8 of the rnote repository at ff7e780a.

import Definitions.hex_09.hex_57.Def_RNotes_PartII_Chapter04_Entry_4_3_6
import Definitions.hex_45.hex_14.Def_RNotes_PartII_Chapter04_Entry_4_3_7_Limit

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.8

The source proves this identity by coupling its two displayed series to
Entry 4.3.6.  Algebraically, the identity is also the immediate `b=a^2`
specialization of the homogeneous Entry 4.3.7 theorem.  We use that shorter
route for the all-parameter corrected theorem and retain the source's
Entry 4.3.6 route in the audit documentation.

The printed quotients are not defined for every complex `a` on the chapter
disk.  The homogeneous specialization is valid without exclusions; on a
sufficient nonvanishing locus it recovers the literal display.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_8

open RNotes Filter Topology
open scoped BigOperators

noncomputable section

/-- Candidate ledger metadata for Andrews--Berndt, Part II, Entry 4.3.8.

Exact source ID: `AB-LN-P2-C04-ENTRY-04.03.08-P01`.  Locators are kept
separate: notebook page 28, displayed printed page 93 / one-based full-volume
PDF page 101, with the proof continuing on printed page 94 / PDF page 102.
The source kind is a
printed analytic identity, stated for arbitrary complex `a`, on the Chapter
4 disk `‖q‖ < 1`.  Literally, `n` ranges over `ℕ`, the left denominator is
`(-a*q;q)_(2*n)`, the right denominator is `(-a*q;q)_n`, and the right
exponent is `n*(5*n+1)/2`.

Status: `SOURCE-FALSE` for the unrestricted ordinary quotient sentence: the
source's arbitrary-`a` wording omits regularity of those denominators and
therefore does not by itself define the displayed quotients at every
parameter.  The existing
`statement` preserves the literal quotient presentation, while
`clearedStatement` records the separate denominator-cleared correction; the
two are not silently identified.  No proof-registration attribute is added
by this statement-layer metadata. -/
def candidateSourceId : String :=
  "AB-LN-P2-C04-ENTRY-04.03.08-P01"

/-- The ambient Chapter 4 disk inherited by the entry. -/
def sourceDomain (_a q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand of equation (4.3.4). -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) /
    Upstream.finiteQPoch (-a * q) q (2 * n)

/-- The right summand of equation (4.3.4). -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n *
      (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (3 * n) *
      q ^ (n * (5 * n + 1) / 2) /
    Upstream.finiteQPoch (-a * q) q n

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- Entry 4.3.8 in its literal ordinary-quotient presentation. -/
noncomputable def statement (a q : ℂ) : Prop :=
  leftSeries a q = rightSeries a q

/-- Nonvanishing of every negative prefix printed in equation (4.3.4). -/
def denominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, Upstream.finiteQPoch (-a * q) q n ≠ 0

/-- A sufficient ordinary locus for the printed display. -/
def literalDomain (a q : ℂ) : Prop :=
  sourceDomain a q ∧ denominatorAdmissible a q

/-- The printed parameter range contains a left summand with zero denominator
and nonzero numerator. -/
theorem source_left_pole :
    sourceDomain (-2) (1 / 2) ∧
      Upstream.finiteQPoch (-(-2 : ℂ) * (1 / 2 : ℂ))
          (1 / 2 : ℂ) 2 = 0 ∧
      (-1 : ℂ) ^ 1 * (-2 : ℂ) ^ (2 * 1) *
          (1 / 2 : ℂ) ^ (1 * (1 + 1)) ≠ 0 := by
  constructor
  · norm_num [sourceDomain, Complex.norm_real]
  · constructor <;> norm_num [Upstream.finiteQPoch]

/-- The same parameter choice makes the displayed `n=1` right denominator
zero while its numerator remains nonzero. -/
theorem source_right_pole :
    sourceDomain (-2) (1 / 2) ∧
      Upstream.finiteQPoch (-(-2 : ℂ) * (1 / 2 : ℂ))
          (1 / 2 : ℂ) 1 = 0 ∧
      Upstream.finiteQPoch (-(1 / 2 : ℂ)) (1 / 2 : ℂ) 1 *
          (1 - (-2 : ℂ) ^ 2 * (1 / 2 : ℂ) ^ (4 * 1 + 2)) *
          (-2 : ℂ) ^ (3 * 1) *
          (1 / 2 : ℂ) ^ (1 * (5 * 1 + 1) / 2) ≠ 0 := by
  constructor
  · norm_num [sourceDomain, Complex.norm_real]
  · constructor <;> norm_num [Upstream.finiteQPoch]

/-! ## Minimal denominator clearing -/

/-- The single infinite product needed to clear the displayed denominators. -/
noncomputable def negativeInfinity (a q : ℂ) : ℂ :=
  Entry_4_2_16.denominatorInfinity a q

/-- The complementary negative tail following a printed prefix. -/
noncomputable def negativeTail (a q : ℂ) (n : ℕ) : ℂ :=
  Entry_4_2_16.denominatorTail a q n

noncomputable def clearedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) *
    negativeTail a q (2 * n)

noncomputable def clearedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n *
      (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (3 * n) *
      q ^ (n * (5 * n + 1) / 2) * negativeTail a q n

noncomputable def clearedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedLeftTerm a q n

noncomputable def clearedRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedRightTerm a q n

/-- The minimal homogeneous correction: only the genuine negative product
has been cleared. -/
noncomputable def clearedStatement (a q : ℂ) : Prop :=
  clearedLeftSeries a q = clearedRightSeries a q

theorem aNegativeEvenTail_eq_negativeTail (a q : ℂ) (n : ℕ) :
    Entry_4_3_7.aNegativeEvenTail a q n = negativeTail a q (2 * n) := by
  unfold Entry_4_3_7.aNegativeEvenTail negativeTail
    Entry_4_2_16.denominatorTail
  congr 1
  rw [pow_succ']
  ring

/-- At `b=a^2`, the Entry 4.3.7 left summand has exactly one extra positive
infinite-product factor. -/
theorem left437_b_eq_sq_factor
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Entry_4_3_7.clearedLeftTerm a (a ^ 2) q n =
      Entry_4_3_5.aPositiveInfinity a q * clearedLeftTerm a q n := by
  have heuler := Entry_4_3_5.euler_sq_prefix_ne_zero q
    (a := a) (b := a ^ 2) hq n
  unfold Entry_4_3_7.clearedLeftTerm clearedLeftTerm
  rw [Entry_4_3_5.H435_b_eq_sq, aNegativeEvenTail_eq_negativeTail]
  field_simp [heuler]

/-- The finite positive prefix and the specialized `b` tail combine into
the positive infinite product times the negative tail. -/
theorem positivePrefix_bTail_factor
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch (a * q) q n *
        Entry_4_3_5.bTail (a ^ 2) q n =
      Entry_4_3_5.aPositiveInfinity a q * negativeTail a q n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) q hq n
  have hpair := qPochhammerInfinity_mul_neg (a * q ^ (n + 1)) q hq
  have hposArg : (a * q) * q ^ n = a * q ^ (n + 1) := by
    rw [pow_succ']
    ring
  have hnegArg : -(a * q ^ (n + 1)) = (-a * q) * q ^ n := by
    rw [pow_succ']
    ring
  have hsqArg : (a * q ^ (n + 1)) ^ 2 =
      a ^ 2 * q ^ (2 * n + 2) := by
    calc
      _ = a ^ 2 * (q ^ (n + 1)) ^ 2 := by rw [mul_pow]
      _ = a ^ 2 * q ^ (2 * n + 2) := by
        rw [← pow_mul]
        congr 2
        omega
  unfold Entry_4_3_5.bTail Entry_4_3_5.aPositiveInfinity negativeTail
    Entry_4_2_16.denominatorTail
  rw [hposArg] at hsplit
  rw [hnegArg, hsqArg] at hpair
  calc
    Upstream.finiteQPoch (a * q) q n *
        qPochhammerInfinity (a ^ 2 * q ^ (2 * n + 2)) (q ^ 2) =
      Upstream.finiteQPoch (a * q) q n *
        (qPochhammerInfinity (a * q ^ (n + 1)) q *
          qPochhammerInfinity ((-a * q) * q ^ n) q) := by rw [hpair]
    _ = qPochhammerInfinity (a * q) q *
        qPochhammerInfinity ((-a * q) * q ^ n) q := by
      rw [hsplit]
      ring

/-- The Entry 4.3.7 right summand has the same single extra factor. -/
theorem right437_b_eq_sq_factor
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Entry_4_3_7.clearedRightTerm a (a ^ 2) q n =
      Entry_4_3_5.aPositiveInfinity a q * clearedRightTerm a q n := by
  have heuler := Entry_4_3_5.euler_prefix_ne_zero q
    (a := a) (b := a ^ 2) hq n
  have hqpair :=
    RNotes.PartII.Chapter02.Entry_2_3_1.finiteQPoch_mul_neg q q n
  have htail := positivePrefix_bTail_factor a q hq n
  unfold Entry_4_3_7.clearedRightTerm clearedRightTerm
  rw [Entry_4_3_5.H435_b_eq_sq]
  field_simp [heuler]
  rw [← hqpair]
  have hapow : a ^ (2 * n) * a ^ n = a ^ (3 * n) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    Upstream.finiteQPoch (a * q) q n * a ^ (2 * n) *
          (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (-q) q n) *
          (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n *
          q ^ (n * (5 * n + 1) / 2) * Entry_4_3_5.bTail (a ^ 2) q n =
      (Upstream.finiteQPoch (a * q) q n *
          Entry_4_3_5.bTail (a ^ 2) q n) *
        (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (-q) q n *
          (1 - a ^ 2 * q ^ (4 * n + 2)) *
          (a ^ (2 * n) * a ^ n) *
          q ^ (n * (5 * n + 1) / 2)) := by ring
    _ = (Entry_4_3_5.aPositiveInfinity a q * negativeTail a q n) *
        (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (-q) q n *
          (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (3 * n) *
          q ^ (n * (5 * n + 1) / 2)) := by rw [htail, hapow]
    _ = Entry_4_3_5.aPositiveInfinity a q *
        (Upstream.finiteQPoch (-q) q n *
          (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (3 * n) *
          q ^ (n * (5 * n + 1) / 2) * negativeTail a q n) *
        Upstream.finiteQPoch q q n := by ring
  ring

theorem left437Series_b_eq_sq_factor (a q : ℂ) (hq : ‖q‖ < 1) :
    Entry_4_3_7.clearedLeftSeries a (a ^ 2) q =
      Entry_4_3_5.aPositiveInfinity a q * clearedLeftSeries a q := by
  unfold Entry_4_3_7.clearedLeftSeries clearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (left437_b_eq_sq_factor a q hq)

theorem right437Series_b_eq_sq_factor (a q : ℂ) (hq : ‖q‖ < 1) :
    Entry_4_3_7.clearedRightSeries a (a ^ 2) q =
      Entry_4_3_5.aPositiveInfinity a q * clearedRightSeries a q := by
  unfold Entry_4_3_7.clearedRightSeries clearedRightSeries
  rw [← tsum_mul_left]
  exact tsum_congr (right437_b_eq_sq_factor a q hq)

/-- Entry 4.3.7 supplies the product-multiplied minimal identity without any
cancellation. -/
theorem specialized_product_identity (a q : ℂ) (hq : ‖q‖ < 1) :
    Entry_4_3_5.aPositiveInfinity a q * clearedLeftSeries a q =
      Entry_4_3_5.aPositiveInfinity a q * clearedRightSeries a q := by
  calc
    _ = Entry_4_3_7.clearedLeftSeries a (a ^ 2) q :=
      (left437Series_b_eq_sq_factor a q hq).symm
    _ = Entry_4_3_7.clearedRightSeries a (a ^ 2) q :=
      Entry_4_3_7.entry437_cleared_identity a (a ^ 2) q hq
    _ = _ := right437Series_b_eq_sq_factor a q hq

/-! ## Normal convergence in the parameter -/

theorem continuous_negativeTail_parameter
    (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Continuous (fun a : ℂ => negativeTail a q n) := by
  exact Entry_4_2_16.continuous_denominatorTail_parameter q hq n

theorem continuous_clearedLeftSeries_parameter
    (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => clearedLeftSeries a q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let K : ℝ := R ^ 2
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Ct, hCt0, hCt⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound q hq R hR0
  have hmajor : Summable (fun n : ℕ =>
      Ct * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left Ct
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedLeftTerm x q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      exact ((((continuous_const.mul (continuous_id.pow (2 * n))).mul
        continuous_const).mul
        (continuous_negativeTail_parameter q hq (2 * n)))).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxpow : ‖x‖ ^ (2 * n) ≤ R ^ (2 * n) :=
        pow_le_pow_left₀ (norm_nonneg x) hxR (2 * n)
      have htail : ‖negativeTail x q (2 * n)‖ ≤ Ct := hCt x hxR (2 * n)
      have hweight : ‖q ^ (n * (n + 1))‖ ≤ ‖q ^ (n ^ 2)‖ := by
        simp only [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      unfold clearedLeftTerm
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
      have h1 :
          ‖x‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1)) ≤
            R ^ (2 * n) * ‖q‖ ^ (n ^ 2) :=
        mul_le_mul hxpow (by simpa [norm_pow] using hweight)
          (by positivity) (by positivity)
      have h2 :
          (‖x‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1))) *
              ‖negativeTail x q (2 * n)‖ ≤
            (R ^ (2 * n) * ‖q‖ ^ (n ^ 2)) * Ct :=
        mul_le_mul h1 htail (norm_nonneg _) (by positivity)
      calc
        1 * ‖x‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1)) *
              ‖negativeTail x q (2 * n)‖ ≤
            R ^ (2 * n) * ‖q‖ ^ (n ^ 2) * Ct := by simpa using h2
        _ = Ct * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
          dsimp [K]
          rw [← pow_mul]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [clearedLeftSeries] using
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

theorem continuous_clearedRightSeries_parameter
    (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => clearedRightSeries a q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let K : ℝ := R ^ 3
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Ct, hCt0, hCt⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound q hq R hR0
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)).trans (hCq 0)
  let D : ℝ := Cq * (1 + R ^ 2) * Ct
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedRightTerm x q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hf : Continuous
          (fun x : ℂ => 1 - x ^ 2 * q ^ (4 * n + 2)) := by fun_prop
      exact (((((continuous_const.mul hf).mul
        (continuous_id.pow (3 * n))).mul continuous_const).mul
        (continuous_negativeTail_parameter q hq n))).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) hxR 2
      have hfactor : ‖1 - x ^ 2 * q ^ (4 * n + 2)‖ ≤ 1 + R ^ 2 := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖x ^ 2 * q ^ (4 * n + 2)‖ := norm_sub_le _ _
          _ ≤ 1 + R ^ 2 := by
            simp only [norm_one, norm_mul, norm_pow]
            have hpow : ‖q‖ ^ (4 * n + 2) ≤ 1 :=
              pow_le_one₀ (norm_nonneg q) hq.le
            nlinarith [mul_le_mul hx2 hpow (by positivity) (by positivity)]
      have hxpow : ‖x‖ ^ (3 * n) ≤ R ^ (3 * n) :=
        pow_le_pow_left₀ (norm_nonneg x) hxR (3 * n)
      have htail : ‖negativeTail x q n‖ ≤ Ct := hCt x hxR n
      have hexp : n ^ 2 ≤ n * (5 * n + 1) / 2 := by
        rw [Entry_4_3_7.sourceExponent437_eq]
        omega
      have hweight :
          ‖q ^ (n * (5 * n + 1) / 2)‖ ≤ ‖q ^ (n ^ 2)‖ := by
        simp only [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
      unfold clearedRightTerm
      simp only [norm_mul, norm_pow]
      have h1 :
          ‖Upstream.finiteQPoch (-q) q n‖ *
              ‖1 - x ^ 2 * q ^ (4 * n + 2)‖ ≤
            Cq * (1 + R ^ 2) :=
        mul_le_mul (hCq n) hfactor (norm_nonneg _) (by positivity)
      have h2 :
          (‖Upstream.finiteQPoch (-q) q n‖ *
              ‖1 - x ^ 2 * q ^ (4 * n + 2)‖) * ‖x‖ ^ (3 * n) ≤
            (Cq * (1 + R ^ 2)) * R ^ (3 * n) :=
        mul_le_mul h1 hxpow (by positivity) (by positivity)
      have h3 :
          ((‖Upstream.finiteQPoch (-q) q n‖ *
              ‖1 - x ^ 2 * q ^ (4 * n + 2)‖) * ‖x‖ ^ (3 * n)) *
              ‖q‖ ^ (n * (5 * n + 1) / 2) ≤
            ((Cq * (1 + R ^ 2)) * R ^ (3 * n)) * ‖q‖ ^ (n ^ 2) :=
        mul_le_mul h2 (by simpa [norm_pow] using hweight)
          (by positivity) (by positivity)
      have h4 :
          (((‖Upstream.finiteQPoch (-q) q n‖ *
              ‖1 - x ^ 2 * q ^ (4 * n + 2)‖) * ‖x‖ ^ (3 * n)) *
              ‖q‖ ^ (n * (5 * n + 1) / 2)) * ‖negativeTail x q n‖ ≤
            (((Cq * (1 + R ^ 2)) * R ^ (3 * n)) * ‖q‖ ^ (n ^ 2)) * Ct :=
        mul_le_mul h3 htail (norm_nonneg _) (by positivity)
      calc
        ‖Upstream.finiteQPoch (-q) q n‖ *
              ‖1 - x ^ 2 * q ^ (4 * n + 2)‖ * ‖x‖ ^ (3 * n) *
              ‖q‖ ^ (n * (5 * n + 1) / 2) * ‖negativeTail x q n‖ ≤
            Cq * (1 + R ^ 2) * R ^ (3 * n) *
              ‖q‖ ^ (n ^ 2) * Ct := h4
        _ = D * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
          dsimp [D, K]
          rw [← pow_mul]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [clearedRightSeries] using
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

/-! ## Removal of the extra positive product -/

def positiveExceptional (q : ℂ) : Set ℂ :=
  Set.range (fun m : ℕ => (q ^ (m + 1))⁻¹)

theorem positiveExceptional_countable (q : ℂ) :
    (positiveExceptional q).Countable :=
  Set.countable_range _

theorem positiveRegular_dense (q : ℂ) :
    Dense (positiveExceptional q)ᶜ :=
  (positiveExceptional_countable q).dense_compl ℂ

theorem positivePrefixAdmissible_of_not_mem
    (a q : ℂ) (hq0 : q ≠ 0) (ha : a ∉ positiveExceptional q) :
    ∀ n : ℕ, Upstream.finiteQPoch (a * q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro m
  change 1 - (a * q) * q ^ m ≠ 0
  intro hzero
  have hmul : a * q ^ (m + 1) = 1 := by
    have h1 := (sub_eq_zero.mp hzero).symm
    rw [pow_succ']
    simpa [mul_assoc] using h1
  have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hvalue : a = (q ^ (m + 1))⁻¹ := by
    field_simp [hqpow]
    exact hmul
  apply ha
  exact ⟨m, hvalue.symm⟩

theorem positiveInfinity_ne_zero_of_not_mem
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ∉ positiveExceptional q) :
    Entry_4_3_5.aPositiveInfinity a q ≠ 0 := by
  unfold Entry_4_3_5.aPositiveInfinity
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) q hq
    (positivePrefixAdmissible_of_not_mem a q hq0 ha)

theorem correctedIdentity (a q : ℂ) (hq : sourceDomain a q) :
    clearedStatement a q := by
  unfold clearedStatement
  by_cases hq0 : q = 0
  · subst q
    have hpos : Entry_4_3_5.aPositiveInfinity a 0 ≠ 0 := by
      unfold Entry_4_3_5.aPositiveInfinity
      apply qPochhammerInfinity_ne_zero_of_finiteQPoch (a * 0) 0 (by norm_num)
      intro n
      simpa using
        (finiteQPoch_ne_zero_of_norm_lt_one 0 0
          (by norm_num) (by norm_num) n)
    exact mul_left_cancel₀ hpos (specialized_product_identity a 0 (by norm_num))
  · have hclosure : a ∈ closure (positiveExceptional q)ᶜ := by
      rw [(positiveRegular_dense q).closure_eq]
      exact Set.mem_univ a
    obtain ⟨u, huMem, huLim⟩ := mem_closure_iff_seq_limit.mp hclosure
    have hseq : ∀ j : ℕ, clearedLeftSeries (u j) q =
        clearedRightSeries (u j) q := by
      intro j
      exact mul_left_cancel₀
        (positiveInfinity_ne_zero_of_not_mem (u j) q hq hq0 (huMem j))
        (specialized_product_identity (u j) q hq)
    have hL :=
      (continuous_clearedLeftSeries_parameter q hq).continuousAt.tendsto.comp huLim
    have hR :=
      (continuous_clearedRightSeries_parameter q hq).continuousAt.tendsto.comp huLim
    have hR' : Tendsto (fun j : ℕ => clearedLeftSeries (u j) q)
        atTop (𝓝 (clearedRightSeries a q)) := by
      convert hR using 1 <;> (try rfl)
      funext j
      exact hseq j
    exact tendsto_nhds_unique hL hR'

/-! ## Summability and recovery of the printed quotients -/

theorem clearedLeftTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (clearedLeftTerm a q) := by
  let K : ℝ := ‖a‖ ^ 2
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Ct, hCt0, hCt⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      q hq ‖a‖ (norm_nonneg a)
  have hmajor : Summable (fun n : ℕ =>
      Ct * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left Ct
  apply hmajor.of_norm_bounded
  intro n
  have htail : ‖negativeTail a q (2 * n)‖ ≤ Ct := hCt a le_rfl (2 * n)
  have hweight : ‖q ^ (n * (n + 1))‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  unfold clearedLeftTerm
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  have h1 :
      ‖a‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1)) ≤
        ‖a‖ ^ (2 * n) * ‖q‖ ^ (n ^ 2) :=
    mul_le_mul_of_nonneg_left (by simpa [norm_pow] using hweight) (by positivity)
  have h2 := mul_le_mul h1 htail (by positivity) (by positivity)
  calc
    1 * ‖a‖ ^ (2 * n) * ‖q‖ ^ (n * (n + 1)) *
          ‖negativeTail a q (2 * n)‖ ≤
        ‖a‖ ^ (2 * n) * ‖q‖ ^ (n ^ 2) * Ct := by simpa using h2
    _ = Ct * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
      dsimp [K]
      rw [← pow_mul]
      ring

theorem clearedRightTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (clearedRightTerm a q) := by
  let K : ℝ := ‖a‖ ^ 3
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Ct, hCt0, hCt⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      q hq ‖a‖ (norm_nonneg a)
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)).trans (hCq 0)
  let D : ℝ := Cq * (1 + ‖a‖ ^ 2) * Ct
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hfactor : ‖1 - a ^ 2 * q ^ (4 * n + 2)‖ ≤ 1 + ‖a‖ ^ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖a ^ 2 * q ^ (4 * n + 2)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖a‖ ^ 2 := by
        simp only [norm_one, norm_mul, norm_pow]
        have hpow : ‖q‖ ^ (4 * n + 2) ≤ 1 :=
          pow_le_one₀ (norm_nonneg q) hq.le
        nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ‖a‖ ^ 2)]
  have htail : ‖negativeTail a q n‖ ≤ Ct := hCt a le_rfl n
  have hexp : n ^ 2 ≤ n * (5 * n + 1) / 2 := by
    rw [Entry_4_3_7.sourceExponent437_eq]
    omega
  have hweight :
      ‖q ^ (n * (5 * n + 1) / 2)‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  unfold clearedRightTerm
  simp only [norm_mul, norm_pow]
  have h1 := mul_le_mul (hCq n) hfactor (norm_nonneg _) (by positivity)
  have h2 :
      (‖Upstream.finiteQPoch (-q) q n‖ *
          ‖1 - a ^ 2 * q ^ (4 * n + 2)‖) * ‖a‖ ^ (3 * n) ≤
        (Cq * (1 + ‖a‖ ^ 2)) * ‖a‖ ^ (3 * n) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 := mul_le_mul h2 (by simpa [norm_pow] using hweight)
    (by positivity) (by positivity)
  have h4 := mul_le_mul h3 htail (by positivity) (by positivity)
  calc
    ‖Upstream.finiteQPoch (-q) q n‖ *
          ‖1 - a ^ 2 * q ^ (4 * n + 2)‖ * ‖a‖ ^ (3 * n) *
          ‖q‖ ^ (n * (5 * n + 1) / 2) * ‖negativeTail a q n‖ ≤
        (Cq * (1 + ‖a‖ ^ 2)) * ‖a‖ ^ (3 * n) *
          ‖q‖ ^ (n ^ 2) * Ct := h4
    _ = D * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
      dsimp [D, K]
      rw [← pow_mul]
      ring

theorem negativeInfinity_ne_zero_of_literalDomain
    (a q : ℂ) (h : literalDomain a q) :
    negativeInfinity a q ≠ 0 := by
  unfold negativeInfinity Entry_4_2_16.denominatorInfinity
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch (-a * q) q h.1 h.2

theorem leftTerm_bridge
    (a q : ℂ) (h : literalDomain a q) (n : ℕ) :
    negativeInfinity a q * leftTerm a q n = clearedLeftTerm a q n := by
  have hsplit := Entry_4_2_16.denominatorInfinity_eq_finite_mul_tail
    a q h.1 (2 * n)
  have hden := h.2 (2 * n)
  have hden' : Upstream.finiteQPoch (-(a * q)) q (n * 2) ≠ 0 := by
    convert hden using 1 <;> (try rfl) <;> congr 1 <;> ring
  unfold negativeInfinity leftTerm clearedLeftTerm negativeTail
  rw [hsplit]
  field_simp [hden, hden']
  let C : ℂ := a ^ (n * 2) * q ^ n * q ^ (n ^ 2) *
    Entry_4_2_16.denominatorTail a q (n * 2)
  calc
    _ = (Upstream.finiteQPoch (-(a * q)) q (n * 2) *
          (Upstream.finiteQPoch (-(a * q)) q (n * 2))⁻¹) * C := by
      dsimp [C]
      ring
    _ = C := by rw [mul_inv_cancel₀ hden']; simp
    _ = _ := by dsimp [C]; ring

theorem rightTerm_bridge
    (a q : ℂ) (h : literalDomain a q) (n : ℕ) :
    negativeInfinity a q * rightTerm a q n = clearedRightTerm a q n := by
  have hsplit := Entry_4_2_16.denominatorInfinity_eq_finite_mul_tail
    a q h.1 n
  have hden := h.2 n
  have hden' : Upstream.finiteQPoch (-(a * q)) q n ≠ 0 := by
    convert hden using 1 <;> (try rfl) <;> congr 1 <;> ring
  unfold negativeInfinity rightTerm clearedRightTerm negativeTail
  rw [hsplit]
  field_simp [hden, hden']

theorem leftSeries_bridge (a q : ℂ) (h : literalDomain a q) :
    negativeInfinity a q * leftSeries a q = clearedLeftSeries a q := by
  unfold leftSeries clearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (leftTerm_bridge a q h)

theorem rightSeries_bridge (a q : ℂ) (h : literalDomain a q) :
    negativeInfinity a q * rightSeries a q = clearedRightSeries a q := by
  unfold rightSeries clearedRightSeries
  rw [← tsum_mul_left]
  exact tsum_congr (rightTerm_bridge a q h)

theorem leftTerm_summable_of_literalDomain
    (a q : ℂ) (h : literalDomain a q) :
    Summable (leftTerm a q) := by
  apply (summable_mul_left_iff (negativeInfinity_ne_zero_of_literalDomain a q h)).mp
  exact (clearedLeftTerm_summable a q h.1).congr fun n =>
    (leftTerm_bridge a q h n).symm

theorem rightTerm_summable_of_literalDomain
    (a q : ℂ) (h : literalDomain a q) :
    Summable (rightTerm a q) := by
  apply (summable_mul_left_iff (negativeInfinity_ne_zero_of_literalDomain a q h)).mp
  exact (clearedRightTerm_summable a q h.1).congr fun n =>
    (rightTerm_bridge a q h n).symm

/-- On the sufficient ordinary locus, the minimal homogeneous theorem
recovers equation (4.3.4) exactly. -/
theorem relationToSource (a q : ℂ) (h : literalDomain a q) :
    statement a q := by
  unfold statement
  apply mul_left_cancel₀ (negativeInfinity_ne_zero_of_literalDomain a q h)
  calc
    negativeInfinity a q * leftSeries a q = clearedLeftSeries a q :=
      leftSeries_bridge a q h
    _ = clearedRightSeries a q := correctedIdentity a q h.1
    _ = negativeInfinity a q * rightSeries a q :=
      (rightSeries_bridge a q h).symm

end

end RNotes.PartII.Chapter04.Entry_4_3_8


