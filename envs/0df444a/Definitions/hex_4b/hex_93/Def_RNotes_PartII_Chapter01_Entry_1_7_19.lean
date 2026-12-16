-- Prove2me | Definitions.hex_4b.hex_93.Def_RNotes_PartII_Chapter01_Entry_1_7_19
-- name    : RNotes_PartII_Chapter01_Entry_1_7_19
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:27:12.762363+00:00
-- url     : https://prove2.me/theorems/4b93f97d-3079-5cf4-af7e-2a7d4a458244
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_19
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_19` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 38 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_19 of the rnote repository at ff7e780a.

import Definitions.hex_4b.hex_f9.Def_RNotes_PartII_Chapter01_Entry_1_7_18

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 1.7.19

Entry 1.7.19, notebook page 26 and printed page 41, defines coefficients
`c_n` by

    sum n>=0 c_n lambda^n =
      (-a*lambda;q)_infinity /
        ((b*lambda;q)_infinity (c*lambda;q)_infinity)

and evaluates their triangularly weighted sum as

    sum n>=0 c_n q^(n(n+1)/2) =
      (-c*q;q)_infinity *
        sum n>=0 (-a/b;q)_n b^n q^(n(n+1)/2) /
          ((q;q)_n (-c*q;q)_n).

The printed right side contains the removable quotient `a/b` and may also
contain a genuinely zero finite denominator.  We therefore encode
`b^n*(-a/b;q)_n` by the homogeneous product
`product_(j<n) (b+a*q^j)` and cancel `(-c*q;q)_n` against the outside
infinite product.  The corrected identity is defined for every `a,b,c` when
`|q|<1`.

The proof follows the source's elementary argument.  The coefficient is a
finite Cauchy convolution.  After multiplication by the triangular power,
the resulting double series splits into two triangular powers and the mixed
factor `q^(m*k)`.  Euler's identity sums each `k`-row to the required shifted
infinite product.  Explicit absolute-summability estimates justify both the
antidiagonal regrouping and the rowwise evaluation.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_19

open RNotes
open scoped BigOperators

/-! ## Coefficients and the two forms of the target identity -/

/-- The standing Chapter 1 hypothesis on the base.  It guarantees that all
Euler denominators are nonzero and supplies the quadratic decay used below. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Regularity of a family of finite q-Pochhammer denominators.  The source
does not state this condition for `(-c*q;q)_n`. -/
def DenominatorAdmissible (z q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch z q n ≠ 0

/-- The source notation is literal only when `a/b` is defined in the usual
sense and all displayed right-hand denominators are nonzero. -/
def SourceRegularity (b c q : ℂ) : Prop :=
  b ≠ 0 ∧ DenominatorAdmissible (-c * q) q

/-- The homogeneous continuation of `b^n*(-a/b;q)_n`.  Its factors are
`b+a*q^j`, so it remains meaningful at `b=0`. -/
noncomputable def homogeneousNumerator (a b q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer b (-a) q n

/-- The first coefficient axis in the finite convolution defining `c_n`. -/
noncomputable def firstCoefficient (a b q : ℂ) (n : ℕ) : ℂ :=
  homogeneousNumerator a b q n /
    RNotes.Upstream.finiteQPoch q q n

/-- The coefficient `c_n` obtained from the source generating function.
Writing it as a finite convolution avoids choosing a power-series quotient
and exposes the exact two indices used in the source proof. -/
noncomputable def coefficient (a b c q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    firstCoefficient a b q (n - k) *
      (c ^ k / RNotes.Upstream.finiteQPoch q q k)

/-- The triangularly weighted left summand in Entry 1.7.19. -/
noncomputable def leftTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  coefficient a b c q n *
    q ^ RNotesQseries.triangular n

/-- The triangularly weighted coefficient series on the left. -/
noncomputable def leftSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b c q n

/-- After cancelling `(-c*q;q)_n` against the outside product, the `n`th
right summand contains the shifted tail `(-c*q^(n+1);q)_infinity`. -/
noncomputable def continuedRightTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((-c * q) * q ^ n) q *
    (homogeneousNumerator a b q n *
      q ^ RNotesQseries.triangular n /
        RNotes.Upstream.finiteQPoch q q n)

/-- The denominator-free right side of the corrected entry. -/
noncomputable def continuedRightSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedRightTerm a b c q n

/-- The corrected, everywhere-defined form of Entry 1.7.19. -/
noncomputable def correctedStatement (a b c q : ℂ) : Prop :=
  leftSeries a b c q = continuedRightSeries a b c q

/-- The right summand exactly as printed, retaining both `a/b` and the
finite `(-c*q;q)_n` denominator. -/
noncomputable def literalRightTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-a / b) q n * b ^ n *
      q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (-c * q) q n)

/-- The series on the printed right side before multiplication by
`(-c*q;q)_infinity`. -/
noncomputable def literalRightSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b c q n

/-- Entry 1.7.19 in its literal quotient notation. -/
noncomputable def literalStatement (a b c q : ℂ) : Prop :=
  leftSeries a b c q =
    qPochhammerInfinity (-c * q) q * literalRightSeries a b c q

/-! ## Defects in the unrestricted printed parameters -/

/-- The chapter condition alone neither excludes the quotient `a/0` nor a
zero `(-c*q;q)_1` denominator.  Thus the source formula requires either
regularity assumptions or the homogeneous, denominator-free continuation. -/
theorem chapterDomain_does_not_imply_sourceRegularity :
    (∃ b c q : ℂ, chapterDomain q ∧ b = 0 ∧
      ¬ SourceRegularity b c q) ∧
      (∃ c q : ℂ, chapterDomain q ∧
        ¬ DenominatorAdmissible (-c * q) q) := by
  constructor
  · refine ⟨0, 0, 0, by norm_num [chapterDomain], rfl, ?_⟩
    simp [SourceRegularity]
  · refine ⟨-2, (1 / 2 : ℂ), ?_, ?_⟩
    · norm_num [chapterDomain, Complex.norm_real]
    · intro h
      have hbad := h 1
      norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## The coefficient generating function -/

/-- The analytic generating series attached to the finite convolution
`coefficient`.  The theorem below identifies it with the product quotient
used to define `c_n` in the source. -/
noncomputable def coefficientGeneratingSeries
    (a b c q lambda : ℂ) : ℂ :=
  ∑' n : ℕ, coefficient a b c q n * lambda ^ n

/-- The Cauchy-product kernel for the coefficient generating function. -/
noncomputable def generatingDoubleTerm
    (a b c q lambda : ℂ) (m k : ℕ) : ℂ :=
  (firstCoefficient a b q m * lambda ^ m) *
    ((c ^ k / RNotes.Upstream.finiteQPoch q q k) * lambda ^ k)

/-- When `b` is nonzero, the homogeneous first axis is exactly the
q-binomial term with parameter `-a/b` and argument `b*lambda`. -/
theorem firstCoefficient_mul_pow_eq_qBinomialTerm
    (a b q lambda : ℂ) (m : ℕ) (hb : b ≠ 0) :
    firstCoefficient a b q m * lambda ^ m =
      qBinomialTerm (-a / b) q (b * lambda) m := by
  unfold firstCoefficient homogeneousNumerator qBinomialTerm
    qBinomialCoefficient
  rw [Entry_1_6_1.affinePochhammer_eq_scaled b (-a) q m hb,
    mul_pow]
  ring

/-- The second convolution axis is the zero-parameter q-binomial term at
`c*lambda`, namely the reciprocal Euler-product series. -/
theorem secondCoefficient_mul_pow_eq_qBinomialTerm
    (c q lambda : ℂ) (k : ℕ) :
    (c ^ k / RNotes.Upstream.finiteQPoch q q k) * lambda ^ k =
      qBinomialTerm 0 q (c * lambda) k := by
  unfold qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter, mul_pow]
  ring

/-- On the natural disk of the two q-binomial expansions, the generating
Cauchy kernel is absolutely summable. -/
theorem generatingDoubleTerm_summable
    (a b c q lambda : ℂ) (hq : chapterDomain q) (hb : b ≠ 0)
    (hblambda : ‖b * lambda‖ < 1) (hclambda : ‖c * lambda‖ < 1) :
    Summable (Function.uncurry (generatingDoubleTerm a b c q lambda)) := by
  have hfirst := qBinomialSeries_summable
    (-a / b) q (b * lambda) hq hblambda
  have hsecond := qBinomialSeries_summable
    0 q (c * lambda) hq hclambda
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖qBinomialTerm (-a / b) q (b * lambda) p.1‖ *
        ‖qBinomialTerm 0 q (c * lambda) p.2‖) :=
    hfirst.norm.mul_of_nonneg hsecond.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨m, k⟩
  rw [Function.uncurry_apply_pair, generatingDoubleTerm,
    firstCoefficient_mul_pow_eq_qBinomialTerm a b q lambda m hb,
    secondCoefficient_mul_pow_eq_qBinomialTerm c q lambda k]
  rw [norm_mul]

/-- On one antidiagonal, the generating Cauchy kernel is `c_n*lambda^n`.
This is the finite Cauchy-product rule underlying the source's first
calculation. -/
theorem generatingAntidiagonal_eq_coefficientTerm
    (a b c q lambda : ℂ) (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      generatingDoubleTerm a b c q lambda p.1 p.2) =
      coefficient a b c q n * lambda ^ n := by
  let f : ℕ × ℕ → ℂ := fun p =>
    generatingDoubleTerm a b c q lambda p.1 p.2
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        generatingDoubleTerm a b c q lambda p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          generatingDoubleTerm a b c q lambda p.2 p.1 := by
      first | exact (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm
            | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm; simp only [f] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm; simp only [f] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta f; simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm)
            | simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm
    _ = ∑ k ∈ Finset.range (n + 1),
          generatingDoubleTerm a b c q lambda (n - k) k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = ∑ k ∈ Finset.range (n + 1),
          (firstCoefficient a b q (n - k) *
            (c ^ k / RNotes.Upstream.finiteQPoch q q k)) *
              lambda ^ n := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      unfold generatingDoubleTerm
      calc
        firstCoefficient a b q (n - k) * lambda ^ (n - k) *
              (c ^ k / RNotes.Upstream.finiteQPoch q q k * lambda ^ k) =
            (firstCoefficient a b q (n - k) *
              (c ^ k / RNotes.Upstream.finiteQPoch q q k)) *
                (lambda ^ (n - k) * lambda ^ k) := by ring
        _ = (firstCoefficient a b q (n - k) *
              (c ^ k / RNotes.Upstream.finiteQPoch q q k)) *
                lambda ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
    _ = coefficient a b c q n * lambda ^ n := by
      rw [coefficient, Finset.sum_mul]

/-- Antidiagonal regrouping identifies the generating series with its
absolutely convergent Cauchy double series. -/
theorem generatingDoubleSeries_eq_coefficientGeneratingSeries
    (a b c q lambda : ℂ) (hq : chapterDomain q) (hb : b ≠ 0)
    (hblambda : ‖b * lambda‖ < 1) (hclambda : ‖c * lambda‖ < 1) :
    (∑' p : ℕ × ℕ,
      generatingDoubleTerm a b c q lambda p.1 p.2) =
      coefficientGeneratingSeries a b c q lambda := by
  have hdouble := generatingDoubleTerm_summable
    a b c q lambda hq hb hblambda hclambda
  calc
    (∑' p : ℕ × ℕ,
        generatingDoubleTerm a b c q lambda p.1 p.2) =
        ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          generatingDoubleTerm a b c q lambda p.1 p.2 :=
      Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hdouble
    _ = ∑' n : ℕ, coefficient a b c q n * lambda ^ n := by
      exact tsum_congr fun n =>
        generatingAntidiagonal_eq_coefficientTerm a b c q lambda n
    _ = coefficientGeneratingSeries a b c q lambda := rfl

/-- Rowwise Fubini evaluation expresses the generating double series as the
product of the two q-binomial series used by the source. -/
theorem generatingDoubleSeries_eq_qBinomialProduct
    (a b c q lambda : ℂ) (hq : chapterDomain q) (hb : b ≠ 0)
    (hblambda : ‖b * lambda‖ < 1) (hclambda : ‖c * lambda‖ < 1) :
    (∑' p : ℕ × ℕ,
      generatingDoubleTerm a b c q lambda p.1 p.2) =
      qBinomialSeries (-a / b) q (b * lambda) *
        qBinomialSeries 0 q (c * lambda) := by
  have hdouble := generatingDoubleTerm_summable
    a b c q lambda hq hb hblambda hclambda
  have hiter : HasSum
      (fun m : ℕ => ∑' k : ℕ,
        generatingDoubleTerm a b c q lambda m k)
      (∑' p : ℕ × ℕ,
        generatingDoubleTerm a b c q lambda p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun m => (hdouble.prod_factor m).hasSum
  calc
    (∑' p : ℕ × ℕ,
        generatingDoubleTerm a b c q lambda p.1 p.2) =
        ∑' m : ℕ, ∑' k : ℕ,
          generatingDoubleTerm a b c q lambda m k := hiter.tsum_eq.symm
    _ = ∑' m : ℕ,
          qBinomialTerm (-a / b) q (b * lambda) m *
            qBinomialSeries 0 q (c * lambda) := by
      apply tsum_congr
      intro m
      rw [qBinomialSeries, ← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [generatingDoubleTerm,
        firstCoefficient_mul_pow_eq_qBinomialTerm a b q lambda m hb,
        secondCoefficient_mul_pow_eq_qBinomialTerm c q lambda k]
    _ = (∑' m : ℕ, qBinomialTerm (-a / b) q (b * lambda) m) *
          qBinomialSeries 0 q (c * lambda) := by
      rw [tsum_mul_right]
    _ = qBinomialSeries (-a / b) q (b * lambda) *
          qBinomialSeries 0 q (c * lambda) := rfl

/-- The finite convolution really is the coefficient sequence defined by
the source generating function.  This closes the semantic gap between our
homogeneous coefficient definition and the printed infinite-product ratio. -/
theorem coefficientGeneratingFunction
    (a b c q lambda : ℂ) (hq : chapterDomain q) (hb : b ≠ 0)
    (hblambda : ‖b * lambda‖ < 1) (hclambda : ‖c * lambda‖ < 1) :
    coefficientGeneratingSeries a b c q lambda =
      qPochhammerInfinity (-a * lambda) q /
        (qPochhammerInfinity (b * lambda) q *
          qPochhammerInfinity (c * lambda) q) := by
  have hdoubleLeft :=
    generatingDoubleSeries_eq_coefficientGeneratingSeries
      a b c q lambda hq hb hblambda hclambda
  have hdoubleRight := generatingDoubleSeries_eq_qBinomialProduct
    a b c q lambda hq hb hblambda hclambda
  have hfirst := qBinomialTheorem
    (-a / b) q (b * lambda) hq hblambda
  have hsecond := qBinomialTheorem 0 q (c * lambda) hq hclambda
  have hparameter : (-a / b) * (b * lambda) = -a * lambda := by
    field_simp [hb]
  have hzero : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  calc
    coefficientGeneratingSeries a b c q lambda =
        qBinomialSeries (-a / b) q (b * lambda) *
          qBinomialSeries 0 q (c * lambda) :=
      hdoubleLeft.symm.trans hdoubleRight
    _ = (qPochhammerInfinity (-a * lambda) q /
          qPochhammerInfinity (b * lambda) q) *
        (1 / qPochhammerInfinity (c * lambda) q) := by
      rw [hfirst, hsecond, hparameter, zero_mul, hzero]
    _ = qPochhammerInfinity (-a * lambda) q /
        (qPochhammerInfinity (b * lambda) q *
          qPochhammerInfinity (c * lambda) q) := by ring

/-! ## Absolute convergence of the common double series -/

/-- Each factor of the homogeneous numerator has norm at most
`|b|+|a|`; hence the whole finite product has an exponential bound.  This
elementary estimate is enough because the later triangular q-power decays
quadratically. -/
theorem norm_homogeneousNumerator_le (a b q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    ‖homogeneousNumerator a b q n‖ ≤ (‖b‖ + ‖a‖) ^ n := by
  induction n with
  | zero => simp [homogeneousNumerator, Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [homogeneousNumerator,
        Entry_1_6_1.affinePochhammer_succ, norm_mul, pow_succ]
      apply mul_le_mul ih ?_ (norm_nonneg _) (pow_nonneg (by positivity) _)
      calc
        ‖b - -a * q ^ n‖ ≤ ‖b‖ + ‖-a * q ^ n‖ := norm_sub_le _ _
        _ = ‖b‖ + ‖a‖ * ‖q‖ ^ n := by
          rw [norm_mul, norm_neg, norm_pow]
        _ ≤ ‖b‖ + ‖a‖ * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = ‖b‖ + ‖a‖ := by ring

/-- The first coefficient axis, after multiplication by its triangular
q-power, is absolutely summable for arbitrary `a,b`.  Uniform boundedness of
the inverse Euler prefixes leaves an entire triangular-power majorant. -/
theorem firstCoefficient_triangular_summable (a b q : ℂ)
    (hq : chapterDomain q) :
    Summable (fun n : ℕ =>
      firstCoefficient a b q n *
        q ^ RNotesQseries.triangular n) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hC0 : 0 ≤ C :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hC 0)
  have hmajor : Summable (fun n : ℕ =>
      C * ((‖b‖ + ‖a‖) ^ n *
        ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      (‖b‖ + ‖a‖) q (by positivity) hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [firstCoefficient, div_eq_mul_inv, norm_mul, norm_mul]
  calc
    ‖homogeneousNumerator a b q n‖ *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
            ‖q ^ RNotesQseries.triangular n‖ ≤
        (‖b‖ + ‖a‖) ^ n * C *
          ‖q ^ RNotesQseries.triangular n‖ := by
      gcongr
      · exact norm_homogeneousNumerator_le a b q n hq
      · exact hC n
    _ = C * ((‖b‖ + ‖a‖) ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by ring

/-- The common double-series kernel.  Its two coordinates are the
homogeneous q-binomial coefficient axis and Euler's entire-series axis; the
mixed q-power is the cross term in `triangular (m+k)`. -/
noncomputable def doubleTerm (a b c q : ℂ) (m k : ℕ) : ℂ :=
  firstCoefficient a b q m *
    q ^ RNotesQseries.triangular m *
      Entry_1_4_6.eulerParameterTerm q c k * q ^ (m * k)

/-- The common kernel is absolutely summable.  Both axes are entire
triangular-power series, and `|q|^(m*k)` is at most one. -/
theorem doubleTerm_summable (a b c q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm a b c q)) := by
  have hfirst := firstCoefficient_triangular_summable a b q hq
  have heuler := Entry_1_4_8.eulerParameterSeries_summable q c hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖firstCoefficient a b q p.1 *
        q ^ RNotesQseries.triangular p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q c p.2‖) :=
    hfirst.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨m, k⟩
  have hcross : ‖q‖ ^ (m * k) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖Function.uncurry (doubleTerm a b c q) (m, k)‖ =
        ‖firstCoefficient a b q m *
          q ^ RNotesQseries.triangular m‖ *
            ‖Entry_1_4_6.eulerParameterTerm q c k‖ *
              ‖q‖ ^ (m * k) := by
      rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul,
        norm_pow]
    _ ≤ ‖firstCoefficient a b q m *
          q ^ RNotesQseries.triangular m‖ *
            ‖Entry_1_4_6.eulerParameterTerm q c k‖ * 1 := by
      gcongr
    _ = ‖firstCoefficient a b q m *
          q ^ RNotesQseries.triangular m‖ *
            ‖Entry_1_4_6.eulerParameterTerm q c k‖ := by ring

/-! ## Antidiagonals recover the coefficient series -/

/-- On total degree `n=m+k`, the two triangular powers and the mixed power
combine to `q^(n(n+1)/2)`.  What remains is precisely one summand of the
finite coefficient convolution. -/
theorem doubleTerm_totalDegree (a b c q : ℂ) (m k : ℕ) :
    doubleTerm a b c q m k =
      (firstCoefficient a b q m *
        (c ^ k / RNotes.Upstream.finiteQPoch q q k)) *
          q ^ RNotesQseries.triangular (m + k) := by
  have htri := Entry_1_7_1.triangular_add m k
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [htri, pow_add, pow_add]
  ring

/-- One antidiagonal of the common double series is the corresponding
weighted coefficient `c_n*q^(n(n+1)/2)`. -/
theorem antidiagonalSum_eq_leftTerm (a b c q : ℂ) (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, doubleTerm a b c q p.1 p.2) =
      leftTerm a b c q n := by
  let f : ℕ × ℕ → ℂ := fun p => doubleTerm a b c q p.1 p.2
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, doubleTerm a b c q p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          doubleTerm a b c q p.2 p.1 := by
      first | exact (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm
            | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm; simp only [f] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm; simp only [f] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta f; simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm)
            | simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)).symm
    _ =
        ∑ k ∈ Finset.range (n + 1),
          doubleTerm a b c q (n - k) k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = ∑ k ∈ Finset.range (n + 1),
          (firstCoefficient a b q (n - k) *
            (c ^ k / RNotes.Upstream.finiteQPoch q q k)) *
              q ^ RNotesQseries.triangular n := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [doubleTerm_totalDegree]
      rw [Nat.sub_add_cancel hkn]
    _ = leftTerm a b c q n := by
      rw [leftTerm, coefficient, Finset.sum_mul]

/-- Absolute convergence permits regrouping the common double series by
total degree; the antidiagonal evaluation then gives the entire left side. -/
theorem doubleSeries_eq_leftSeries (a b c q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) =
      leftSeries a b c q := by
  have hdouble := doubleTerm_summable a b c q hq
  calc
    (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) =
        ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          doubleTerm a b c q p.1 p.2 :=
      Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hdouble
    _ = ∑' n : ℕ, leftTerm a b c q n := by
      exact tsum_congr fun n => antidiagonalSum_eq_leftTerm a b c q n
    _ = leftSeries a b c q := rfl

/-! ## Euler row evaluation gives the continued right side -/

/-- Moving the mixed factor into Euler's parameter turns the `k`-fiber into
the entire Euler series at `c*q^m`. -/
theorem doubleTerm_eq_rowTerm (a b c q : ℂ) (m k : ℕ) :
    doubleTerm a b c q m k =
      (firstCoefficient a b q m *
        q ^ RNotesQseries.triangular m) *
          Entry_1_4_6.eulerParameterTerm q (c * q ^ m) k := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's identity evaluates one row as the shifted product appearing in
the denominator-free right summand. -/
theorem row_eq_continuedRightTerm (a b c q : ℂ) (m : ℕ)
    (hq : chapterDomain q) :
    (∑' k : ℕ, doubleTerm a b c q m k) =
      continuedRightTerm a b c q m := by
  calc
    (∑' k : ℕ, doubleTerm a b c q m k) =
        ∑' k : ℕ, (firstCoefficient a b q m *
          q ^ RNotesQseries.triangular m) *
            Entry_1_4_6.eulerParameterTerm q (c * q ^ m) k := by
      exact tsum_congr fun k => doubleTerm_eq_rowTerm a b c q m k
    _ =
        (firstCoefficient a b q m *
          q ^ RNotesQseries.triangular m) *
            Entry_1_4_6.eulerParameterSeries q (c * q ^ m) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = (firstCoefficient a b q m *
          q ^ RNotesQseries.triangular m) *
        qPochhammerInfinity (-(c * q ^ m) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (c * q ^ m) hq]
    _ = continuedRightTerm a b c q m := by
      unfold firstCoefficient continuedRightTerm
      rw [show -(c * q ^ m) * q = (-c * q) * q ^ m by ring]
      ring

/-- Fubini's theorem for the absolutely summable common kernel identifies
its value with the continued right series. -/
theorem doubleSeries_eq_continuedRightSeries (a b c q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) =
      continuedRightSeries a b c q := by
  have hdouble := doubleTerm_summable a b c q hq
  have hiter : HasSum
      (fun m : ℕ => ∑' k : ℕ, doubleTerm a b c q m k)
      (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun m => (hdouble.prod_factor m).hasSum
  rw [continuedRightSeries]
  calc
    (∑' p : ℕ × ℕ, doubleTerm a b c q p.1 p.2) =
        ∑' m : ℕ, ∑' k : ℕ, doubleTerm a b c q m k :=
      hiter.tsum_eq.symm
    _ = ∑' m : ℕ, continuedRightTerm a b c q m := by
      exact tsum_congr fun m => row_eq_continuedRightTerm a b c q m hq

/-! ## Corrected identity and literal source bridge -/

/-- The antidiagonal and row evaluations of the same absolutely summable
double series prove the denominator-free form of Entry 1.7.19. -/
theorem correctedIdentity (a b c q : ℂ) (hq : chapterDomain q) :
    correctedStatement a b c q := by
  rw [correctedStatement]
  exact (doubleSeries_eq_leftSeries a b c q hq).symm.trans
    (doubleSeries_eq_continuedRightSeries a b c q hq)

/-- Away from `b=0`, the homogeneous numerator is the printed finite
q-Pochhammer numerator multiplied by `b^n`. -/
theorem homogeneousNumerator_eq_literal (a b q : ℂ) (n : ℕ)
    (hb : b ≠ 0) :
    homogeneousNumerator a b q n =
      b ^ n * RNotes.Upstream.finiteQPoch (-a / b) q n := by
  exact Entry_1_6_1.affinePochhammer_eq_scaled b (-a) q n hb

/-- Under the source regularity conditions, multiplication by the outside
infinite product converts each literal right summand into its shifted-product
continuation. -/
theorem product_mul_literalRightTerm (a b c q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hregular : SourceRegularity b c q) :
    qPochhammerInfinity (-c * q) q * literalRightTerm a b c q n =
      continuedRightTerm a b c q n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-c * q) q hq n
  have hc := hregular.2 n
  have hc' : RNotes.Upstream.finiteQPoch (-(c * q)) q n ≠ 0 := by
    simpa [neg_mul] using hc
  have heuler := finiteEulerPochhammer_ne_zero q hq n
  rw [hsplit, literalRightTerm, continuedRightTerm,
    homogeneousNumerator_eq_literal a b q n hregular.1]
  field_simp [hc, hc', heuler]

/-- The corrected theorem specializes to the formula exactly as printed
whenever its quotient and finite denominators are regular.  The first
conjunct also certifies that our finite convolution is exactly the source's
generating-function definition of `c_n`. -/
theorem relationToSource (a b c q lambda : ℂ) (hq : chapterDomain q)
    (hregular : SourceRegularity b c q)
    (hblambda : ‖b * lambda‖ < 1) (hclambda : ‖c * lambda‖ < 1) :
    coefficientGeneratingSeries a b c q lambda =
        qPochhammerInfinity (-a * lambda) q /
          (qPochhammerInfinity (b * lambda) q *
            qPochhammerInfinity (c * lambda) q) ∧
      correctedStatement a b c q ∧ literalStatement a b c q := by
  have hgenerating := coefficientGeneratingFunction
    a b c q lambda hq hregular.1 hblambda hclambda
  have hcorrected := correctedIdentity a b c q hq
  refine ⟨hgenerating, hcorrected, ?_⟩
  · rw [correctedStatement] at hcorrected
    rw [literalStatement]
    calc
      leftSeries a b c q = continuedRightSeries a b c q := hcorrected
      _ = qPochhammerInfinity (-c * q) q *
          literalRightSeries a b c q := by
        rw [literalRightSeries, continuedRightSeries]
        calc
          (∑' n : ℕ, continuedRightTerm a b c q n) =
              ∑' n : ℕ, qPochhammerInfinity (-c * q) q *
                literalRightTerm a b c q n := by
            exact tsum_congr fun n =>
              (product_mul_literalRightTerm a b c q n hq hregular).symm
          _ = qPochhammerInfinity (-c * q) q *
              ∑' n : ℕ, literalRightTerm a b c q n := by
            rw [tsum_mul_left]

end RNotes.PartII.Chapter01.Entry_1_7_19


