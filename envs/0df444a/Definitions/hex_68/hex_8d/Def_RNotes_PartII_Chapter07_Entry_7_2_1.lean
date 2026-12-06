-- Prove2me | Definitions.hex_68.hex_8d.Def_RNotes_PartII_Chapter07_Entry_7_2_1
-- name    : RNotes_PartII_Chapter07_Entry_7_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:48:49.130052+00:00
-- url     : https://prove2.me/theorems/688dac0a-c96d-5c78-9758-3631c12b82e5
-- title:
--   Lost Notebook formalization support module PartII.Chapter07.Entry_7_2_1
-- statement:
--   Support module `RNotes.PartII.Chapter07.Entry_7_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter07.Entry_7_2_1 of the rnote repository at 10f18208.

import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 7.2.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 7.2.1,
printed pages 150--152 (one-based full-volume PDF pages 157--159), records
equation (7.2.4):

    sum n>=0 a^n b^n q^(n^2) / ((-a*q;q)_n (-b*q;q)_n)
      = sum n>=0 (-1)^n a^(2*n) b^n q^(2*n^2)
          / ((-a*q;q)_n (-b*q;q)_(2*n))
        + sum n>=0 (-1)^n a^(2*n+1) b^(n+1)
            q^(2*n^2+3*n+1)
          / ((-a*q;q)_n (-b*q;q)_(2*n+1)).

The source calls `a` and `b` arbitrary.  This is not literal quotient
semantics: for example `q=1/2` and `a=-2` make `(-a*q;q)_1=0`.  This file
therefore separates the printed disk from the regular locus before encoding
the functional-equation proof.

The source gives two proofs.  The first is a Durfee-rectangle generating
function argument.  The second proves that the left series and the sum of the
two right series satisfy the same recurrence (7.2.9) and uses analyticity at
`(0,0)` for uniqueness.  The declarations below establish the source syntax,
the domain defect, absolute convergence, and the left-series recurrence.  The
matching right-series recurrence and analytic uniqueness step remain the
honest frontier; no source proof role is registered here yet.
-/

namespace RNotes.PartII.Chapter07.Entry_7_2_1

open RNotes
open scoped BigOperators

/-- Candidate ledger mapping for the source item formalized in this file. -/
def candidateSourceId : String :=
  "AB-LN-P2-C07-ENTRY-07.02.01-P01"

/-! ## Source syntax and ordinary quotient domain -/

/-- The standing base condition used throughout the volume. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Entry 7.2.1 states no local restriction on `a` or `b`. -/
def printedDomain (_a _b q : ℂ) : Prop :=
  chapterDomain q

/-- Ordinary meaning of one finite q-Pochhammer denominator family. -/
def DenominatorAdmissible (x q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch x q n ≠ 0

/-- Both denominator families appearing in (7.2.4) are regular. -/
def LiteralAdmissible (a b q : ℂ) : Prop :=
  DenominatorAdmissible (-a * q) q ∧
    DenominatorAdmissible (-b * q) q

/-- The left summand of (7.2.4). -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * b ^ n * q ^ (n ^ 2) /
    (RNotes.Upstream.finiteQPoch (-a * q) q n *
      RNotes.Upstream.finiteQPoch (-b * q) q n)

/-- The first, even-denominator summand on the right of (7.2.4). -/
noncomputable def rightEvenTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * b ^ n * q ^ (2 * n ^ 2) /
    (RNotes.Upstream.finiteQPoch (-a * q) q n *
      RNotes.Upstream.finiteQPoch (-b * q) q (2 * n))

/-- The second, odd-denominator summand on the right of (7.2.4). -/
noncomputable def rightOddTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n + 1) * b ^ (n + 1) *
      q ^ (2 * n ^ 2 + 3 * n + 1) /
    (RNotes.Upstream.finiteQPoch (-a * q) q n *
      RNotes.Upstream.finiteQPoch (-b * q) q (2 * n + 1))

/-- The left series of (7.2.4). -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The even-denominator right series of (7.2.4). -/
noncomputable def rightEvenSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightEvenTerm a b q n

/-- The odd-denominator right series of (7.2.4). -/
noncomputable def rightOddSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightOddTerm a b q n

/-- Equation (7.2.4), interpreted as an equality of ordinary complex
series on the explicit regular locus. -/
noncomputable def literalStatement (a b q : ℂ) : Prop :=
  leftSeries a b q = rightEvenSeries a b q + rightOddSeries a b q

@[simp] theorem leftTerm_zero (a b q : ℂ) : leftTerm a b q 0 = 1 := by
  simp [leftTerm]

@[simp] theorem rightEvenTerm_zero (a b q : ℂ) :
    rightEvenTerm a b q 0 = 1 := by
  simp [rightEvenTerm]

/-! ## Failure of the printed parameter domain -/

/-- The source's unrestricted parameter phrase permits a pole in the first
finite denominator family already at index one. -/
theorem printedDomain_allows_a_pole :
    printedDomain (-2) 1 (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible (-2) 1 (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h.1 1
    norm_num [DenominatorAdmissible, RNotes.Upstream.finiteQPoch] at hbad

/-- The symmetric allowed value `b=-2` produces the second denominator
pole, which occurs in all three displayed series. -/
theorem printedDomain_allows_b_pole :
    printedDomain 1 (-2) (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible 1 (-2) (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h.2 1
    norm_num [DenominatorAdmissible, RNotes.Upstream.finiteQPoch] at hbad

/-! ## Functional-equation infrastructure -/

/-- Shifting both source parameters by the base preserves every finite
denominator needed by the three series. -/
theorem literalAdmissible_shift (a b q : ℂ)
    (h : LiteralAdmissible a b q) :
    LiteralAdmissible (a * q) (b * q) q := by
  constructor
  · simpa [DenominatorAdmissible, mul_assoc] using
      (finiteQPoch_shift_ne_zero (-a * q) q h.1)
  · simpa [DenominatorAdmissible, mul_assoc] using
      (finiteQPoch_shift_ne_zero (-b * q) q h.2)

/-- The term shift underlying the left side of source equation (7.2.9).
It is kept cross-multiplied so that the two initial factors remain visible. -/
theorem leftTerm_shift (a b q : ℂ) (n : ℕ)
    (h : LiteralAdmissible a b q) :
    (1 + a * q) * (1 + b * q) * leftTerm a b q (n + 1) =
      a * b * q * leftTerm (a * q) (b * q) q n := by
  have hshift := literalAdmissible_shift a b q h
  have ha := h.1 (n + 1)
  have hb := h.2 (n + 1)
  have has := hshift.1 n
  have hbs := hshift.2 n
  have hheadA : 1 + a * q ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using h.1 1
  have hheadB : 1 + b * q ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using h.2 1
  have hheadB' : 1 + q * b ≠ 0 := by
    simpa [mul_comm] using hheadB
  have has' : RNotes.Upstream.finiteQPoch (-(a * q ^ 2)) q n ≠ 0 := by
    rw [show -(a * q ^ 2) = -(a * q) * q by ring]
    exact has
  have hbs' : RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q n ≠ 0 := by
    rw [show -(q ^ 2 * b) = -(b * q) * q by ring]
    exact hbs
  unfold leftTerm
  rw [finiteQPoch_succ_head, finiteQPoch_succ_head]
  field_simp [ha, hb, has, hbs, has', hbs', hheadA, hheadB, hheadB']
  rw [pow_succ, pow_succ]
  have hexp : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [hexp, pow_add, pow_add]
  ring

/-! ## Absolute convergence on the regular locus -/

/-- A two-denominator quadratic kernel used uniformly for all three source
series.  The index maps permit the right side's lengths `2*n` and `2*n+1`. -/
noncomputable def quotientKernel (A x y q : ℂ) (e i j : ℕ → ℕ)
    (n : ℕ) : ℂ :=
  A ^ n * q ^ (e n) /
    (RNotes.Upstream.finiteQPoch x q (i n) *
      RNotes.Upstream.finiteQPoch y q (j n))

/-- Quadratic q-decay dominates an arbitrary exponential numerator once
both finite denominator sequences converge to nonzero infinite products. -/
theorem quotientKernel_summable
    (A x y q : ℂ) (e i j : ℕ → ℕ)
    (hq : chapterDomain q)
    (hx : DenominatorAdmissible x q)
    (hy : DenominatorAdmissible y q)
    (he : ∀ n : ℕ, n ^ 2 ≤ e n) :
    Summable (quotientKernel A x y q e i j) := by
  have hxinf : qPochhammerInfinity x q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch x q hq hx
  have hyinf : qPochhammerInfinity y q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch y q hq hy
  obtain ⟨Cx, hCx⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      x q hq hxinf
  obtain ⟨Cy, hCy⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      y q hq hyinf
  let K : ℝ := ‖A‖
  let D : ℝ := Cx * Cy
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Chapter04.Entry_4_2_1.summable_pow_mul_square
      K q (norm_nonneg A) hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hweight : ‖q‖ ^ (e n) ≤ ‖q‖ ^ (n ^ 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
  have hCx0 : 0 ≤ Cx := (norm_nonneg _).trans (hCx 0)
  have hCy0 : 0 ≤ Cy := (norm_nonneg _).trans (hCy 0)
  simp only [quotientKernel, div_eq_mul_inv, mul_inv_rev, norm_mul,
    norm_pow]
  have h1 :
      ‖A‖ ^ n * ‖q‖ ^ (e n) ≤ K ^ n * ‖q‖ ^ (n ^ 2) := by
    dsimp [K]
    gcongr
  have h2 := mul_le_mul h1 (hCx (i n)) (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul h2 (hCy (j n)) (norm_nonneg _) (by positivity)
  convert h3 using 1 <;> (try rfl) <;> (try dsimp [D]) <;> ring

/-- Absolute convergence of the left series on its ordinary regular locus. -/
theorem leftTerm_summable (a b q : ℂ)
    (hq : chapterDomain q) (h : LiteralAdmissible a b q) :
    Summable (leftTerm a b q) := by
  have hs := quotientKernel_summable (a * b) (-a * q) (-b * q) q
    (fun n => n ^ 2) id id hq h.1 h.2 (fun n => le_rfl)
  apply hs.congr
  intro n
  simp only [leftTerm, quotientKernel, id_eq, mul_pow]

/-- Absolute convergence of the even-denominator right series. -/
theorem rightEvenTerm_summable (a b q : ℂ)
    (hq : chapterDomain q) (h : LiteralAdmissible a b q) :
    Summable (rightEvenTerm a b q) := by
  have hs := quotientKernel_summable (-(a ^ 2 * b)) (-a * q) (-b * q) q
    (fun n => 2 * n ^ 2) id (fun n => 2 * n) hq h.1 h.2
      (fun n => by nlinarith [Nat.zero_le (n ^ 2)])
  apply hs.congr
  intro n
  have hcoef : (-(a ^ 2 * b)) ^ n =
      (-1 : ℂ) ^ n * a ^ (2 * n) * b ^ n := by
    rw [neg_pow, mul_pow, ← pow_mul]
    simp only [mul_assoc]
  rw [rightEvenTerm, quotientKernel, id_eq, hcoef]

/-- Absolute convergence of the odd-denominator right series.  After
factoring out `a*b*q`, its coefficient has the same quadratic kernel as the
even branch. -/
theorem rightOddTerm_summable (a b q : ℂ)
    (hq : chapterDomain q) (h : LiteralAdmissible a b q) :
    Summable (rightOddTerm a b q) := by
  have hs := quotientKernel_summable (-(a ^ 2 * b)) (-a * q) (-b * q) q
    (fun n => 2 * n ^ 2 + 3 * n + 1) id (fun n => 2 * n + 1)
      hq h.1 h.2 (fun n => by nlinarith [Nat.zero_le n])
  apply hs.mul_left (a * b) |>.congr
  intro n
  have hcoef : (-(a ^ 2 * b)) ^ n =
      (-1 : ℂ) ^ n * a ^ (2 * n) * b ^ n := by
    rw [neg_pow, mul_pow, ← pow_mul]
    simp only [mul_assoc]
  rw [rightOddTerm, quotientKernel, id_eq, hcoef]
  rw [pow_succ, pow_succ]
  ring

/-! ## The left functional equation -/

/-- The left side satisfies source equation (7.2.9), in cross-multiplied
form.  This is the series-level consequence of `leftTerm_shift`; unlike the
printed quotient recurrence, it keeps the two potentially vanishing head
factors explicit. -/
theorem leftSeries_recurrence (a b q : ℂ)
    (hq : chapterDomain q) (h : LiteralAdmissible a b q) :
    (1 + a * q) * (1 + b * q) * (leftSeries a b q - 1) =
      a * b * q * leftSeries (a * q) (b * q) q := by
  have hs := leftTerm_summable a b q hq h
  have hsplit := hs.sum_add_tsum_nat_add 1
  have htail : leftSeries a b q - 1 =
      ∑' n : ℕ, leftTerm a b q (n + 1) := by
    simp only [Finset.sum_range_one, leftTerm_zero] at hsplit
    unfold leftSeries
    rw [← hsplit]
    ring
  rw [htail, ← tsum_mul_left]
  calc
    (∑' n : ℕ,
        (1 + a * q) * (1 + b * q) * leftTerm a b q (n + 1)) =
        ∑' n : ℕ, a * b * q * leftTerm (a * q) (b * q) q n := by
      exact tsum_congr (leftTerm_shift a b q · h)
    _ = a * b * q * leftSeries (a * q) (b * q) q := by
      rw [leftSeries, tsum_mul_left]

end RNotes.PartII.Chapter07.Entry_7_2_1


