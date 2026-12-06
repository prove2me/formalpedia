-- Prove2me | Definitions.hex_cd.hex_1e.Def_RNotes_PartII_Chapter02_Entry_2_2_3
-- name    : RNotes_PartII_Chapter02_Entry_2_2_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:13:48.018159+00:00
-- url     : https://prove2.me/theorems/cd1e11fc-5297-5968-8e3b-887158c307d2
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.Entry_2_2_3
-- statement:
--   Support module `RNotes.PartII.Chapter02.Entry_2_2_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 47 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.Entry_2_2_3 of the rnote repository at 10f18208.

import Definitions.hex_70.hex_6e.Def_RNotes_PartII_Chapter02_FiniteConfluentSears
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 2.2.3

The source obtains this transformation by sending an upper parameter in
Sears--Thomae to infinity.  We use a more elementary route.  A shifted Euler
product expands one side into an absolutely summable double series, and the
finite polynomial identity in `FiniteConfluentSears` evaluates each
antidiagonal.  This has two advantages: the coefficient algebra never divides
by a parameter, and the corrected theorem remains valid for arbitrary complex
`a`, `b`, and `c`.

The printed formula uses `a` and `b` in denominators despite saying that the
parameters are arbitrary.  Consequently this file keeps three layers
separate: the literal source expression on its regular locus, a
denominator-free corrected identity, and the bridge between them.
-/

namespace RNotes.PartII.Chapter02.Entry_2_2_3

open RNotes
open Filter
open scoped BigOperators Topology

/-- The standing Chapter 2 base condition. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The domain stated in the chapter does not restrict `a`, `b`, or `c`. -/
def printedDomain (_a _b _c q : ℂ) : Prop :=
  chapterDomain q

/-- Regularity of one finite q-Pochhammer denominator family. -/
def DenominatorAdmissible (x q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch x q n ≠ 0

/-- The regular locus of every quotient in the printed display.  The common
factor `(a*q;q)_∞` is a numerator, so its nonvanishing is not required. -/
def LiteralAdmissible (a b c q : ℂ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧
    DenominatorAdmissible (-b * q) q ∧
    DenominatorAdmissible (-c * q) q

/-! ## Homogeneous numerators and the finite coefficient theorem -/

/-- The polynomial continuation of `(-a*q/b;q)_n*b^n`. -/
noncomputable def leftNumerator (a b q : ℂ) (n : ℕ) : ℂ :=
  Chapter01.Entry_1_3_2.scaledFinitePoch b (a * q) q n

/-- The polynomial continuation of `(b*c/a;q)_n*a^n`. -/
noncomputable def rightNumerator (a b c q : ℂ) (n : ℕ) : ℂ :=
  Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n

/-- On `b ≠ 0`, the homogeneous left numerator agrees with the upper
q-Pochhammer quotient written by the source. -/
theorem leftNumerator_eq_literal (a b q : ℂ) (n : ℕ) (hb : b ≠ 0) :
    leftNumerator a b q n =
      RNotes.Upstream.finiteQPoch ((-a * q) / b) q n * b ^ n := by
  symm
  unfold leftNumerator
  simpa only [neg_mul] using
    Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      b (a * q) q hb n

/-- On `a ≠ 0`, the homogeneous right numerator agrees with the upper
q-Pochhammer quotient written by the source. -/
theorem rightNumerator_eq_literal (a b c q : ℂ) (n : ℕ) (ha : a ≠ 0) :
    rightNumerator a b c q n =
      RNotes.Upstream.finiteQPoch ((b * c) / a) q n * a ^ n := by
  symm
  first | exact (Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch a (-(b * c)) q ha n)
        | (have hsimpa_aux := (Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch a (-(b * c)) q ha n); simp only [neg_neg] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch a (-(b * c)) q ha n); simp only [neg_neg] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta neg_neg; simpa only [neg_neg] using (Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch a (-(b * c)) q ha n))
        | simpa only [neg_neg] using (Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch a (-(b * c)) q ha n)

/-- The finite convolution before its evaluation. -/
noncomputable def finiteSliceSum (a b c q : ℂ) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (k + 1),
    RNotes.Upstream.gaussianBinomial q k n *
      rightNumerator a b c q n * b ^ (k - n) *
      q ^ RNotesQseries.triangular n *
      RNotes.Upstream.finiteQPoch
        ((-c * q) * q ^ n) q (k - n)

/-- The finite identity proved without division or restrictions on the base. -/
theorem finiteSlice_eq_leftNumerator (a b c q : ℂ) (k : ℕ) :
    finiteSliceSum a b c q k = leftNumerator a b q k := by
  have hparam (n : ℕ) :
      (-c * q) * q ^ n = -c * q ^ (n + 1) := by
    rw [pow_succ]
    ring
  simpa only [finiteSliceSum, leftNumerator, rightNumerator, hparam] using
    (FiniteConfluentSears.finite_entry_2_2_3_slice a b c q k).symm

/-! ## Literal and denominator-free analytic statements -/

/-- The left summand exactly as printed, before removing its singular
parameter notation and finite `c`-denominator. -/
noncomputable def literalLeftTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch ((-a * q) / b) q n *
      b ^ n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (-c * q) q n)

/-- The source's literal left series. -/
noncomputable def literalLeftSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a b c q n

/-- The right summand exactly as printed, including both parameter-dependent
finite denominators. -/
noncomputable def literalRightTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch ((b * c) / a) q n *
      a ^ n * q ^ (n ^ 2 + n) /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (-b * q) q n *
      RNotes.Upstream.finiteQPoch (-c * q) q n)

/-- The source's literal right series. -/
noncomputable def literalRightSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b c q n

/-- The Andrews--Berndt display, retaining its common `(a*q;q)_∞` factor. -/
noncomputable def literalStatement (a b c q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q /
        qPochhammerInfinity (-b * q) q *
      literalLeftSeries a b c q =
    qPochhammerInfinity (a * q) q * literalRightSeries a b c q

/-- The left summand after absorbing the `c`-denominator into an infinite
tail. -/
noncomputable def leftExtendedTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((-c * q) * q ^ n) q *
    leftNumerator a b q n * q ^ RNotesQseries.triangular n /
      RNotes.Upstream.finiteQPoch q q n

/-- The corrected left series after absorbing the removable `c`-denominator. -/
noncomputable def leftExtendedSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, leftExtendedTerm a b c q n

/-- The right summand after absorbing both parameter-dependent denominators
into infinite tails. -/
noncomputable def rightExtendedTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((-b * q) * q ^ n) q *
    qPochhammerInfinity ((-c * q) * q ^ n) q *
      rightNumerator a b c q n * q ^ (n ^ 2 + n) /
        RNotes.Upstream.finiteQPoch q q n

/-- The corrected right series after absorbing both removable lower
denominators. -/
noncomputable def rightExtendedSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, rightExtendedTerm a b c q n

/-- The arbitrary-parameter continuation proved in this file. -/
noncomputable def correctedStatement (a b c q : ℂ) : Prop :=
  leftExtendedSeries a b c q = rightExtendedSeries a b c q

/-! ## A common double series -/

/-- The quadratically decaying axis term; its remaining `c`-tail is kept
intact for the antidiagonal calculation. -/
noncomputable def rightAxisTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  rightNumerator a b c q n * q ^ (n ^ 2 + n) /
      RNotes.Upstream.finiteQPoch q q n *
    qPochhammerInfinity ((-c * q) * q ^ n) q

/-- Expanding only the shifted `b`-tail avoids an unnecessary triple series. -/
noncomputable def doubleTerm (a b c q : ℂ) (n m : ℕ) : ℂ :=
  rightAxisTerm a b c q n *
    Chapter01.Entry_1_4_6.eulerParameterTerm q (b * q ^ n) m

/-! ### Absolute convergence -/

/-- The homogeneous right numerator has only exponential growth. -/
theorem norm_rightNumerator_le (a b c q : ℂ) (hq : chapterDomain q)
    (n : ℕ) :
    ‖rightNumerator a b c q n‖ ≤ (‖a‖ + ‖b * c‖) ^ n := by
  unfold rightNumerator
  simpa only [norm_neg] using
    (Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
      a (-(b * c)) q hq n)

/-- Shifted infinite q-product tails are uniformly norm-bounded because
their parameter tends geometrically to zero and the products tend to one. -/
theorem exists_cTail_norm_bound (c q : ℂ) (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖qPochhammerInfinity ((-c * q) * q ^ n) q‖ ≤ C := by
  have ht :
      Tendsto
        (fun n : ℕ => qPochhammerInfinity ((-c * q) * q ^ n) q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow (-c * q) q hq
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  refine ⟨C, ?_, fun n => hC _ ⟨n, rfl⟩⟩
  exact (norm_nonneg (qPochhammerInfinity (-c * q) q)).trans
    (hC _ ⟨0, by simp⟩)

/-- Quadratic q-decay makes the original right axis summable for arbitrary
`a`, `b`, and `c`. -/
theorem rightAxisTerm_summable (a b c q : ℂ) (hq : chapterDomain q) :
    Summable (rightAxisTerm a b c q) := by
  obtain ⟨E, hE⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  obtain ⟨C, hC0, hC⟩ := exists_cTail_norm_bound c q hq
  let K : ℝ := ‖a‖ + ‖b * c‖
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hE0 : 0 ≤ E :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hE 0)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hmajor : Summable (fun n : ℕ =>
      (E * C) *
        (K ^ n *
          ‖(q ^ 2) ^ RNotesQseries.triangular n‖)) :=
    (Chapter01.EntirePochSeries.summable_pow_mul_triangular
      K (q ^ 2) hK0 hq2).mul_left (E * C)
  apply hmajor.of_norm_bounded
  intro n
  have hpower :
      (q ^ 2) ^ RNotesQseries.triangular n =
        q ^ (n ^ 2 + n) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
    congr 1
    ring
  simp only [rightAxisTerm, div_eq_mul_inv, norm_mul]
  rw [← hpower]
  calc
    ‖rightNumerator a b c q n‖ *
          ‖(q ^ 2) ^ RNotesQseries.triangular n‖ *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
          ‖qPochhammerInfinity ((-c * q) * q ^ n) q‖ ≤
        K ^ n * ‖(q ^ 2) ^ RNotesQseries.triangular n‖ * E * C := by
      gcongr
      · simpa only [K] using norm_rightNumerator_le a b c q hq n
      · exact hE n
      · exact hC n
    _ = (E * C) *
          (K ^ n *
            ‖(q ^ 2) ^ RNotesQseries.triangular n‖) := by ring

/-- Moving the Euler parameter from `b` to `b*q^n` can only decrease each
term norm in the open unit disk. -/
theorem norm_eulerParameterTerm_shift_le (b q : ℂ)
    (hq : chapterDomain q) (n m : ℕ) :
    ‖Chapter01.Entry_1_4_6.eulerParameterTerm q (b * q ^ n) m‖ ≤
      ‖Chapter01.Entry_1_4_6.eulerParameterTerm q b m‖ := by
  have hrewrite :
      Chapter01.Entry_1_4_6.eulerParameterTerm q (b * q ^ n) m =
        Chapter01.Entry_1_4_6.eulerParameterTerm q b m * q ^ (n * m) := by
    unfold Chapter01.Entry_1_4_6.eulerParameterTerm
    rw [mul_pow, ← pow_mul]
    ring
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [hrewrite, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left hqpow (norm_nonneg _)).trans_eq
    (mul_one _)

/-- The common two-dimensional kernel is absolutely summable; this is the
certificate permitting both rowwise summation and total-degree regrouping. -/
theorem doubleTerm_summable (a b c q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm a b c q)) := by
  have haxis := rightAxisTerm_summable a b c q hq
  have heuler :=
    Chapter01.Entry_1_4_8.eulerParameterSeries_summable q b hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖rightAxisTerm a b c q p.1‖ *
        ‖Chapter01.Entry_1_4_6.eulerParameterTerm q b p.2‖) :=
    haxis.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_eulerParameterTerm_shift_le b q hq n m) (norm_nonneg _)

/-- Euler's product series evaluates a horizontal row as one corrected right
summand. -/
theorem row_eq (a b c q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, doubleTerm a b c q n m) =
      rightExtendedTerm a b c q n := by
  calc
    (∑' m : ℕ, doubleTerm a b c q n m) =
        rightAxisTerm a b c q n *
          Chapter01.Entry_1_4_6.eulerParameterSeries q (b * q ^ n) := by
      unfold doubleTerm Chapter01.Entry_1_4_6.eulerParameterSeries
      rw [tsum_mul_left]
    _ = rightAxisTerm a b c q n *
          qPochhammerInfinity (-(b * q ^ n) * q) q := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        q (b * q ^ n) hq]
    _ = rightExtendedTerm a b c q n := by
      unfold rightAxisTerm rightExtendedTerm
      have hparam : -(b * q ^ n) * q = (-b * q) * q ^ n := by ring
      rw [hparam]
      ring

/-! ## Antidiagonal algebra -/

/-- The coupled quadratic exponent separates into total-degree and internal
triangular exponents. -/
theorem exponent_totalDegree (n m : ℕ) :
    n ^ 2 + n + n * m + RNotesQseries.triangular m =
      RNotesQseries.triangular (n + m) +
        RNotesQseries.triangular n := by
  have hn := RNotesQseries.two_mul_triangular n
  have hm := RNotesQseries.two_mul_triangular m
  have hnm := RNotesQseries.two_mul_triangular (n + m)
  nlinarith

/-- Split the `c`-tail after precisely the number of Euler factors contributed
on the second axis. -/
theorem cTail_split (c q : ℂ) (n m : ℕ) (hq : chapterDomain q) :
    qPochhammerInfinity ((-c * q) * q ^ n) q =
      RNotes.Upstream.finiteQPoch ((-c * q) * q ^ n) q m *
        qPochhammerInfinity ((-c * q) * q ^ (n + m)) q := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    ((-c * q) * q ^ n) q hq m
  simpa only [pow_add, mul_assoc] using h

/-- The finite convolution remaining on a total-degree antidiagonal. -/
noncomputable def finiteConvolution (a b c q : ℂ) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (k + 1),
    (rightNumerator a b c q n * b ^ (k - n) *
        q ^ RNotesQseries.triangular n *
        RNotes.Upstream.finiteQPoch
          ((-c * q) * q ^ n) q (k - n)) /
      (RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch q q (k - n))

/-- Replace the two Euler denominators on one antidiagonal by the common
denominator at the total degree. -/
theorem finiteConvolutionTerm_eq_gaussian (a b c q : ℂ) (k n : ℕ)
    (hq : chapterDomain q) (hn : n ≤ k) :
    (rightNumerator a b c q n * b ^ (k - n) *
        q ^ RNotesQseries.triangular n *
        RNotes.Upstream.finiteQPoch
          ((-c * q) * q ^ n) q (k - n)) /
      (RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch q q (k - n)) =
    (RNotes.Upstream.gaussianBinomial q k n *
      (rightNumerator a b c q n * b ^ (k - n) *
        q ^ RNotesQseries.triangular n *
        RNotes.Upstream.finiteQPoch
          ((-c * q) * q ^ n) q (k - n))) /
      RNotes.Upstream.finiteQPoch q q k := by
  have hnden := finiteEulerPochhammer_ne_zero q hq n
  have hrest := finiteEulerPochhammer_ne_zero q hq (k - n)
  have hkden := finiteEulerPochhammer_ne_zero q hq k
  have hgauss :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer q k n hn
  have hgauss' :
      RNotes.Upstream.gaussianBinomial q k n *
          RNotes.Upstream.finiteQPoch q q n *
          RNotes.Upstream.finiteQPoch q q (k - n) =
        RNotes.Upstream.finiteQPoch q q k := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  have hbase :
      1 /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q q (k - n)) =
        RNotes.Upstream.gaussianBinomial q k n /
          RNotes.Upstream.finiteQPoch q q k := by
    field_simp [hnden, hrest, hkden]
    linear_combination -hgauss'
  calc
    (rightNumerator a b c q n * b ^ (k - n) *
          q ^ RNotesQseries.triangular n *
          RNotes.Upstream.finiteQPoch
            ((-c * q) * q ^ n) q (k - n)) /
        (RNotes.Upstream.finiteQPoch q q n *
          RNotes.Upstream.finiteQPoch q q (k - n)) =
      (rightNumerator a b c q n * b ^ (k - n) *
          q ^ RNotesQseries.triangular n *
          RNotes.Upstream.finiteQPoch
            ((-c * q) * q ^ n) q (k - n)) *
        (1 /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q q (k - n))) := by ring
    _ = (rightNumerator a b c q n * b ^ (k - n) *
          q ^ RNotesQseries.triangular n *
          RNotes.Upstream.finiteQPoch
            ((-c * q) * q ^ n) q (k - n)) *
        (RNotes.Upstream.gaussianBinomial q k n /
          RNotes.Upstream.finiteQPoch q q k) := by rw [hbase]
    _ = (RNotes.Upstream.gaussianBinomial q k n *
          (rightNumerator a b c q n * b ^ (k - n) *
            q ^ RNotesQseries.triangular n *
            RNotes.Upstream.finiteQPoch
              ((-c * q) * q ^ n) q (k - n))) /
        RNotes.Upstream.finiteQPoch q q k := by ring

/-- The denominator-free finite slice evaluates the analytic convolution. -/
theorem finiteConvolution_eq (a b c q : ℂ) (k : ℕ)
    (hq : chapterDomain q) :
    finiteConvolution a b c q k =
      leftNumerator a b q k /
        RNotes.Upstream.finiteQPoch q q k := by
  calc
    finiteConvolution a b c q k =
        finiteSliceSum a b c q k /
          RNotes.Upstream.finiteQPoch q q k := by
      rw [finiteConvolution, finiteSliceSum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n hn
      simpa only [mul_assoc] using
        finiteConvolutionTerm_eq_gaussian a b c q k n hq
          (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    _ = leftNumerator a b q k /
          RNotes.Upstream.finiteQPoch q q k := by
      rw [finiteSlice_eq_leftNumerator]

/-- On a fixed total degree, the double kernel separates into a common
infinite tail and the finite convolution summand. -/
theorem doubleTerm_totalDegree (a b c q : ℂ) (n m k : ℕ)
    (hdegree : n + m = k) (hq : chapterDomain q) :
    doubleTerm a b c q n m =
      qPochhammerInfinity ((-c * q) * q ^ k) q *
        q ^ RNotesQseries.triangular k *
        ((rightNumerator a b c q n * b ^ m *
            q ^ RNotesQseries.triangular n *
            RNotes.Upstream.finiteQPoch
              ((-c * q) * q ^ n) q m) /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q q m)) := by
  subst k
  rw [doubleTerm, rightAxisTerm,
    Chapter01.Entry_1_4_6.eulerParameterTerm,
    cTail_split c q n m hq]
  rw [mul_pow, ← pow_mul]
  have hexp := exponent_totalDegree n m
  have hqpow :
      q ^ (n ^ 2 + n) * q ^ (n * m) *
          q ^ RNotesQseries.triangular m =
        q ^ RNotesQseries.triangular (n + m) *
          q ^ RNotesQseries.triangular n := by
    rw [← pow_add, ← pow_add, hexp, pow_add]
  calc
    rightNumerator a b c q n * q ^ (n ^ 2 + n) /
          RNotes.Upstream.finiteQPoch q q n *
          (RNotes.Upstream.finiteQPoch ((-c * q) * q ^ n) q m *
            qPochhammerInfinity ((-c * q) * q ^ (n + m)) q) *
          (b ^ m * q ^ (n * m) *
              q ^ RNotesQseries.triangular m /
            RNotes.Upstream.finiteQPoch q q m) =
        (rightNumerator a b c q n * b ^ m *
            RNotes.Upstream.finiteQPoch ((-c * q) * q ^ n) q m *
            qPochhammerInfinity ((-c * q) * q ^ (n + m)) q) *
          (q ^ (n ^ 2 + n) * q ^ (n * m) *
            q ^ RNotesQseries.triangular m) /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q q m) := by ring
    _ = (rightNumerator a b c q n * b ^ m *
            RNotes.Upstream.finiteQPoch ((-c * q) * q ^ n) q m *
            qPochhammerInfinity ((-c * q) * q ^ (n + m)) q) *
          (q ^ RNotesQseries.triangular (n + m) *
            q ^ RNotesQseries.triangular n) /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q q m) := by rw [hqpow]
    _ = qPochhammerInfinity ((-c * q) * q ^ (n + m)) q *
          q ^ RNotesQseries.triangular (n + m) *
          ((rightNumerator a b c q n * b ^ m *
              q ^ RNotesQseries.triangular n *
              RNotes.Upstream.finiteQPoch
                ((-c * q) * q ^ n) q m) /
            (RNotes.Upstream.finiteQPoch q q n *
              RNotes.Upstream.finiteQPoch q q m)) := by ring

/-- A complete antidiagonal of the double series is one corrected left
summand.  This is the analytic point at which the division-free finite
identity enters the proof. -/
theorem antidiagonalSum_eq_leftExtendedTerm (a b c q : ℂ) (k : ℕ)
    (hq : chapterDomain q) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      doubleTerm a b c q p.1 p.2) =
      leftExtendedTerm a b c q k := by
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      doubleTerm a b c q p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          qPochhammerInfinity ((-c * q) * q ^ k) q *
            q ^ RNotesQseries.triangular k *
            ((rightNumerator a b c q p.1 * b ^ p.2 *
                q ^ RNotesQseries.triangular p.1 *
                RNotes.Upstream.finiteQPoch
                  ((-c * q) * q ^ p.1) q p.2) /
              (RNotes.Upstream.finiteQPoch q q p.1 *
                RNotes.Upstream.finiteQPoch q q p.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact doubleTerm_totalDegree a b c q p.1 p.2 k
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp) hq
    _ = qPochhammerInfinity ((-c * q) * q ^ k) q *
          q ^ RNotesQseries.triangular k *
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            (rightNumerator a b c q p.1 * b ^ p.2 *
                q ^ RNotesQseries.triangular p.1 *
                RNotes.Upstream.finiteQPoch
                  ((-c * q) * q ^ p.1) q p.2) /
              (RNotes.Upstream.finiteQPoch q q p.1 *
                RNotes.Upstream.finiteQPoch q q p.2)) := by
      rw [Finset.mul_sum]
    _ = qPochhammerInfinity ((-c * q) * q ^ k) q *
          q ^ RNotesQseries.triangular k *
          finiteConvolution a b c q k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rfl
    _ = leftExtendedTerm a b c q k := by
      rw [finiteConvolution_eq a b c q k hq]
      unfold leftExtendedTerm
      ring

/-! ## Two evaluations of the absolutely summable kernel -/

/-- Summing the common kernel by horizontal rows gives the corrected right
series. -/
theorem doubleSeries_eq_rightExtendedSeries (a b c q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) =
      rightExtendedSeries a b c q := by
  have hdouble := doubleTerm_summable a b c q hq
  have hiter :
      HasSum (fun n : ℕ => ∑' m : ℕ, doubleTerm a b c q n m)
        (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) := by
    exact hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [rightExtendedSeries]
  calc
    (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) =
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q n m :=
      hiter.tsum_eq.symm
    _ = ∑' n : ℕ, rightExtendedTerm a b c q n := by
      exact tsum_congr fun n => row_eq a b c q n hq

/-- Regrouping the same kernel by total degree gives the corrected left
series.  Absolute summability justifies the sigma-antidiagonal reindexing. -/
theorem doubleSeries_eq_leftExtendedSeries (a b c q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) =
      leftExtendedSeries a b c q := by
  have hdouble := doubleTerm_summable a b c q hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      doubleTerm a b c q
        (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) := by
    exact e.summable_iff.mpr hdouble
  rw [leftExtendedSeries]
  calc
    (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) =
        ∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a b c q
            (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq
        (fun p : ℕ × ℕ => doubleTerm a b c q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a b c q
            (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a b c q p.1 p.2 := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => doubleTerm a b c q p.1 p.2)
    _ = ∑' k : ℕ, leftExtendedTerm a b c q k := by
      exact tsum_congr fun k =>
        antidiagonalSum_eq_leftExtendedTerm a b c q k hq

/-- The removable continuation of Entry 2.2.3.  It needs only the chapter
hypothesis and is valid for arbitrary complex `a`, `b`, and `c`. -/
theorem correctedIdentity (a b c q : ℂ) (hq : chapterDomain q) :
    correctedStatement a b c q := by
  rw [correctedStatement]
  calc
    leftExtendedSeries a b c q =
        ∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2 :=
      (doubleSeries_eq_leftExtendedSeries a b c q hq).symm
    _ = rightExtendedSeries a b c q :=
      doubleSeries_eq_rightExtendedSeries a b c q hq

/-! ## Bridges to the literal source expression -/

/-- Multiplying the literal left series by `(-c*q;q)_∞` absorbs its finite
`c`-denominator and produces the corrected tail series term by term. -/
theorem cProduct_mul_literalLeftSeries (a b c q : ℂ)
    (hq : chapterDomain q) (hb : b ≠ 0)
    (hc : DenominatorAdmissible (-c * q) q) :
    qPochhammerInfinity (-c * q) q * literalLeftSeries a b c q =
      leftExtendedSeries a b c q := by
  rw [literalLeftSeries, leftExtendedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-c * q) q hq n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hc' : RNotes.Upstream.finiteQPoch (-(c * q)) q n ≠ 0 := by
    simpa only [neg_mul] using hc n
  rw [hsplit]
  unfold literalLeftTerm leftExtendedTerm
  rw [← leftNumerator_eq_literal a b q n hb]
  field_simp [hEuler, hc']

/-- Multiplying the literal right series by both lower infinite products
absorbs both finite parameter-dependent denominators. -/
theorem bcProducts_mul_literalRightSeries (a b c q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0)
    (hb : DenominatorAdmissible (-b * q) q)
    (hc : DenominatorAdmissible (-c * q) q) :
    (qPochhammerInfinity (-b * q) q *
        qPochhammerInfinity (-c * q) q) *
        literalRightSeries a b c q =
      rightExtendedSeries a b c q := by
  rw [literalRightSeries, rightExtendedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hbsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-b * q) q hq n
  have hcsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-c * q) q hq n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hb' : RNotes.Upstream.finiteQPoch (-(b * q)) q n ≠ 0 := by
    simpa only [neg_mul] using hb n
  have hc' : RNotes.Upstream.finiteQPoch (-(q * c)) q n ≠ 0 := by
    rw [show -(q * c) = -c * q by ring]
    exact hc n
  rw [hbsplit, hcsplit]
  unfold literalRightTerm rightExtendedTerm
  rw [← rightNumerator_eq_literal a b c q n ha]
  field_simp [hEuler, hb', hc']

/-- On the literal regular locus, the corrected identity implies Ramanujan's
display exactly as printed.  In particular, the common `(a*q;q)_∞` factor is
retained and is never cancelled. -/
theorem regularLocusIdentity (a b c q : ℂ) (hq : chapterDomain q)
    (h : LiteralAdmissible a b c q) :
    literalStatement a b c q := by
  rcases h with ⟨ha, hb, hbden, hcden⟩
  have hbinf : qPochhammerInfinity (-b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q) q hq hbden
  have hcinf : qPochhammerInfinity (-c * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-c * q) q hq hcden
  have hcorrected := correctedIdentity a b c q hq
  rw [correctedStatement] at hcorrected
  have hleft :=
    cProduct_mul_literalLeftSeries a b c q hq hb hcden
  have hright :=
    bcProducts_mul_literalRightSeries a b c q hq ha hbden hcden
  have hcancelled :
      literalLeftSeries a b c q =
        qPochhammerInfinity (-b * q) q * literalRightSeries a b c q := by
    apply mul_left_cancel₀ hcinf
    calc
      qPochhammerInfinity (-c * q) q * literalLeftSeries a b c q =
          leftExtendedSeries a b c q := hleft
      _ = rightExtendedSeries a b c q := hcorrected
      _ = (qPochhammerInfinity (-b * q) q *
            qPochhammerInfinity (-c * q) q) *
            literalRightSeries a b c q := hright.symm
      _ = qPochhammerInfinity (-c * q) q *
            (qPochhammerInfinity (-b * q) q *
              literalRightSeries a b c q) := by ring
  rw [literalStatement, hcancelled]
  have hbinf' : qPochhammerInfinity (-(q * b)) q ≠ 0 := by
    rw [show -(q * b) = -b * q by ring]
    exact hbinf
  field_simp [hbinf']

/-- The two product-tail equalities record precisely how the corrected
identity is related to the source's quotient notation. -/
theorem relationToSource (a b c q : ℂ) (hq : chapterDomain q)
    (h : LiteralAdmissible a b c q) :
    qPochhammerInfinity (-c * q) q * literalLeftSeries a b c q =
        leftExtendedSeries a b c q ∧
      (qPochhammerInfinity (-b * q) q *
          qPochhammerInfinity (-c * q) q) *
          literalRightSeries a b c q =
        rightExtendedSeries a b c q := by
  rcases h with ⟨ha, hb, hbden, hcden⟩
  exact ⟨
    cProduct_mul_literalLeftSeries a b c q hq hb hcden,
    bcProducts_mul_literalRightSeries a b c q hq ha hbden hcden⟩

/-! ## The defect in the printed parameter domain -/

/-- The printed quantifier admits `a=0`, where `b*c/a` is not ordinary
mathematical quotient syntax. -/
theorem printedDomain_allows_a_zero :
    printedDomain 0 1 1 (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible 0 1 1 (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · intro h
    exact h.1 rfl

/-- The printed quantifier admits `b=0`, where `-a*q/b` is not ordinary
mathematical quotient syntax. -/
theorem printedDomain_allows_b_zero :
    printedDomain 1 0 1 (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible 1 0 1 (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · intro h
    exact h.2.1 rfl

/-- At `q=1/2`, choosing `b=-2` makes the first prefix of
`(-b*q;q)_n` vanish. -/
theorem printedDomain_allows_b_pole :
    printedDomain 1 (-2) 1 (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible 1 (-2) 1 (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h.2.2.1 1
    norm_num [DenominatorAdmissible, RNotes.Upstream.finiteQPoch] at hbad

/-- At `q=1/2`, choosing `c=-2` makes the first prefix of
`(-c*q;q)_n` vanish. -/
theorem printedDomain_allows_c_pole :
    printedDomain 1 1 (-2) (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible 1 1 (-2) (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h.2.2.2 1
    norm_num [DenominatorAdmissible, RNotes.Upstream.finiteQPoch] at hbad

/-- The phrase "arbitrary complex `a,b,c`" is therefore too broad for the
literal quotient notation, although the corrected identity has a removable
continuation to all three parameters. -/
theorem printedDomain_has_literal_failures :
    (printedDomain 0 1 1 (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible 0 1 1 (1 / 2 : ℂ)) ∧
    (printedDomain 1 0 1 (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible 1 0 1 (1 / 2 : ℂ)) ∧
    (printedDomain 1 (-2) 1 (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible 1 (-2) 1 (1 / 2 : ℂ)) ∧
    (printedDomain 1 1 (-2) (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible 1 1 (-2) (1 / 2 : ℂ)) := by
  exact ⟨printedDomain_allows_a_zero,
    printedDomain_allows_b_zero,
    printedDomain_allows_b_pole,
    printedDomain_allows_c_pole⟩

end RNotes.PartII.Chapter02.Entry_2_2_3


