-- Prove2me | Definitions.hex_2d.hex_a1.Def_RNotes_PartII_Chapter01_Entry_1_4_13
-- name    : RNotes_PartII_Chapter01_Entry_1_4_13
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:43:48.820456+00:00
-- url     : https://prove2.me/theorems/2da160e1-381e-5606-8303-bb446fc52942
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_13
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_13` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 37 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_13 of the rnote repository at 163a232e.

import Definitions.hex_c2.hex_7d.Def_RNotes_PartII_Chapter01_Entry_1_4_12

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.13

Andrews--Berndt, Part II, Entry 1.4.13, formula following (1.4.20), printed
page 20 (full-book PDF page 31), states a parity decomposition obtained from
Theorem 1.2.2. The source assumes |a| < 1, in addition to the chapter
convention |q| < 1, but places no restriction on b.

In the source's notation the displayed formula is

    sum m>=0, (a*q)^m / ((q^2;q^2)_m*(b*q;q)_m)
      = 1 / ((a*q;q^2)_infinity*(b*q;q)_infinity)
          * sum m>=0, (a*q;q^2)_m*b^(2*m)*q^(2*m^2+m)/(q;q)_(2*m)
        - 1 / ((a*q^2;q^2)_infinity*(b*q;q)_infinity)
          * sum m>=0, (a*q^2;q^2)_m*b^(2*m+1)
              *q^(2*m^2+3*m+1)/(q;q)_(2*m+1).

That printed domain is defective: (b*q;q)_m occurs in a denominator and can
vanish, for example at q=1/2 and b=2. We therefore distinguish the literal
quotient formula on the explicit regular locus, a denominator-free
continuation, and a product-multiplied theorem for the continuation.

The corrected theorem is proved without the singular parameter limit used in
the book. Euler expansion turns the continued left side into an absolutely
summable double series. A q-binomial column evaluation followed by an
even/odd split gives exactly the two printed right branches.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_13

open RNotes
open scoped Topology

/-! ## Source and corrected formulations -/

/-- The analytic domain actually printed for Entry 1.4.13: the chapter-wide
condition `‖q‖ < 1` together with the entry's condition `‖a‖ < 1`.  The
absence of any condition on `b` is intentional here, because this definition
records the source domain before repairing its finite-denominator defect. -/
def sourceDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a‖ < 1

/-- The regular locus for the source-left series: every finite product
`(b*q;q)_m` that appears in a denominator is nonzero.  Keeping this condition
separate from `sourceDomain` makes the omitted source premise explicit and
allows the cancelled continuation to be stated for arbitrary `b`. -/
def DenominatorAdmissible (b q : ℂ) : Prop :=
  ∀ m : ℕ, RNotes.Upstream.finiteQPoch (b * q) q m ≠ 0

/-- The `m`th summand on the literal left side of Entry 1.4.13.  It retains
both printed finite denominators, so it represents the source formula only on
`DenominatorAdmissible b q`. -/
noncomputable def leftTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  (a * q) ^ m /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m *
      RNotes.Upstream.finiteQPoch (b * q) q m)

/-- The literal source-left series, formed from the printed quotient
summands.  Lean's totalized division makes this a total function, but the
source interpretation is asserted only on the explicit regular locus. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, leftTerm a b q m

/-- The `m`th term after multiplying the literal left side by
`(b*q;q)_infinity` and cancelling its first `m` factors.  The shifted product
tail replaces the possibly singular finite quotient and is defined for every
complex `b`. -/
noncomputable def extendedLeftTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInfinity (b * q ^ (m + 1)) q * (a * q) ^ m /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m

/-- The denominator-free continuation of the product-weighted source-left
side.  This is the analytic object evaluated by the common double-series
argument; finite-prefix factorization later identifies it with
`(b*q;q)_infinity * leftSeries` on the regular locus. -/
noncomputable def extendedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, extendedLeftTerm a b q m

/-- The even-index branch produced by the column evaluation.  Its exponent
`2*m^2+m` is the triangular number of `2*m`, matching the first series printed
on the right of Entry 1.4.13. -/
noncomputable def firstRightTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) m *
      b ^ (2 * m) * q ^ (2 * m ^ 2 + m) /
    RNotes.Upstream.finiteQPoch q q (2 * m)

/-- The first, even-parity series printed on the right of Entry 1.4.13. -/
noncomputable def firstRightSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, firstRightTerm a b q m

/-- The odd-index branch produced by the column evaluation.  Its exponent
`2*m^2+3*m+1` is the triangular number of `2*m+1`; the minus sign belonging to
odd Euler coefficients is kept outside this definition, as in the source. -/
noncomputable def secondRightTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
      b ^ (2 * m + 1) * q ^ (2 * m ^ 2 + 3 * m + 1) /
    RNotes.Upstream.finiteQPoch q q (2 * m + 1)

/-- The second, odd-parity series printed on the right of Entry 1.4.13. -/
noncomputable def secondRightSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, secondRightTerm a b q m

/-- Entry 1.4.13 in its literal quotient form, including the two outside
infinite products exactly as printed.  The proposition is used only with the
regular-locus hypotheses that restore the source meaning of every quotient. -/
noncomputable def statement (a b q : ℂ) : Prop :=
  leftSeries a b q =
    firstRightSeries a b q /
        (qPochhammerInfinity (a * q) (q ^ 2) *
          qPochhammerInfinity (b * q) q) -
      secondRightSeries a b q /
        (qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (b * q) q)

/-- The corrected identity after cancelling `(b*q;q)_infinity` against the
finite `(b*q;q)_m` factors term by term.  It removes every `b`-dependent
denominator while preserving the two source right branches. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  extendedLeftSeries a b q =
    firstRightSeries a b q /
        qPochhammerInfinity (a * q) (q ^ 2) -
      secondRightSeries a b q /
        qPochhammerInfinity (a * q ^ 2) (q ^ 2)

/-- The corrected identity after clearing the two remaining, nonsingular
`a`-dependent infinite products.  This is the algebraic capstone used when a
quotient-free statement is preferable. -/
noncomputable def crossMultipliedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) (q ^ 2) *
      qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
      extendedLeftSeries a b q =
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        firstRightSeries a b q -
      qPochhammerInfinity (a * q) (q ^ 2) *
        secondRightSeries a b q

/-! ## Source-domain audit -/

/-- The printed domain allows a zero (b*q;q)_1 denominator. -/
theorem sourceDomain_not_denominatorAdmissible :
    ∃ a b q : ℂ, sourceDomain a q ∧ ¬ DenominatorAdmissible b q := by
  refine ⟨0, 2, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [sourceDomain, Complex.norm_real]
  · intro h
    have hbad := h 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## Analytic consequences of the corrected domain -/

/-- The geometric q-binomial argument lies inside the open unit disk. -/
theorem norm_aq_lt_one (a q : ℂ) (hsource : sourceDomain a q) :
    ‖a * q‖ < 1 := by
  rw [norm_mul]
  calc
    ‖a‖ * ‖q‖ ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hsource.1.le (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := hsource.2

/-- The odd product parameter also lies inside the open unit disk. -/
theorem norm_aq_sq_lt_one (a q : ℂ) (hsource : sourceDomain a q) :
    ‖a * q ^ 2‖ < 1 := by
  rw [norm_mul]
  have hq2 := Heine.norm_sq_lt_one q hsource.1
  calc
    ‖a‖ * ‖q ^ 2‖ ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hq2.le (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := hsource.2

/-- The two products divided out in the corrected statement are nonzero. -/
theorem correctedProducts_ne_zero (a q : ℂ)
    (hsource : sourceDomain a q) :
    qPochhammerInfinity (a * q) (q ^ 2) ≠ 0 ∧
      qPochhammerInfinity (a * q ^ 2) (q ^ 2) ≠ 0 := by
  have hq2 := Heine.norm_sq_lt_one q hsource.1
  exact ⟨
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (a * q) (q ^ 2) (norm_aq_lt_one a q hsource) hq2,
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (a * q ^ 2) (q ^ 2) (norm_aq_sq_lt_one a q hsource) hq2⟩

/-! ## The common double series -/

/-- The common double-series kernel.  The first factor is the q-binomial
coefficient row in base `q^2`; the second is Euler's coefficient in base `q`;
the coupling `q^(n*m)` is what lets rows reconstruct shifted product tails
and columns reconstruct the two parity branches. -/
noncomputable def doubleTerm (a b q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 (q ^ 2) (a * q) n *
    Entry_1_4_6.eulerParameterTerm q (-b) m * q ^ (n * m)

/-- A row is Euler's series with parameter (-b)*q^n. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      qBinomialTerm 0 (q ^ 2) (a * q) n *
        Entry_1_4_6.eulerParameterTerm q ((-b) * q ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- A column is a q-binomial series with argument (a*q)*q^m. -/
theorem doubleTerm_eq_columnTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      Entry_1_4_6.eulerParameterTerm q (-b) m *
        qBinomialTerm 0 (q ^ 2) ((a * q) * q ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow]
  ring

/-- The common double series is absolutely summable on the printed
`a,q`-domain, with no restriction on `b`.  Separate q-binomial and Euler
majorants dominate the kernel because `‖q‖^(n*m) <= 1`; this is the Fubini
certificate used to interchange its indices. -/
theorem doubleTerm_summable (a b q : ℂ)
    (hsource : sourceDomain a q) :
    Summable (Function.uncurry (doubleTerm a b q)) := by
  have hq2 := Heine.norm_sq_lt_one q hsource.1
  have hBinomial :=
    qBinomialSeries_summable 0 (q ^ 2) (a * q)
      hq2 (norm_aq_lt_one a q hsource)
  have hEuler :=
    Entry_1_4_8.eulerParameterSeries_summable q (-b) hsource.1
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm 0 (q ^ 2) (a * q) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-b) p.2‖) :=
    hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖qBinomialTerm 0 (q ^ 2) (a * q) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-b) m‖ *
          ‖q‖ ^ (n * m) ≤
        (‖qBinomialTerm 0 (q ^ 2) (a * q) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-b) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = ‖qBinomialTerm 0 (q ^ 2) (a * q) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-b) m‖ := by ring

/-! ## Row evaluation -/

/-- Euler's product formula evaluates each row. -/
theorem row_eq (a b q : ℂ) (n : ℕ)
    (hsource : sourceDomain a q) :
    (∑' m : ℕ, doubleTerm a b q n m) =
      qBinomialTerm 0 (q ^ 2) (a * q) n *
        qPochhammerInfinity (b * q ^ (n + 1)) q := by
  calc
    (∑' m : ℕ, doubleTerm a b q n m) =
        ∑' m : ℕ,
          qBinomialTerm 0 (q ^ 2) (a * q) n *
            Entry_1_4_6.eulerParameterTerm q ((-b) * q ^ n) m :=
      tsum_congr (doubleTerm_eq_rowTerm a b q n)
    _ = qBinomialTerm 0 (q ^ 2) (a * q) n *
          Entry_1_4_6.eulerParameterSeries q ((-b) * q ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 (q ^ 2) (a * q) n *
          qPochhammerInfinity (-((-b) * q ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q ((-b) * q ^ n) hsource.1]
    _ = qBinomialTerm 0 (q ^ 2) (a * q) n *
          qPochhammerInfinity (b * q ^ (n + 1)) q := by
      rw [show -((-b) * q ^ n) * q = b * q ^ (n + 1) by
        rw [pow_succ']
        ring]

/-- A row is exactly one term of the continued left series. -/
theorem row_eq_extendedLeftTerm (a b q : ℂ) (n : ℕ)
    (hsource : sourceDomain a q) :
    (∑' m : ℕ, doubleTerm a b q n m) =
      extendedLeftTerm a b q n := by
  rw [row_eq a b q n hsource]
  unfold extendedLeftTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [one_div]
  ring

/-! ## Column evaluation and parity -/

/-- Every column argument remains in the q-binomial disk. -/
theorem norm_columnArgument_lt_one (a q : ℂ)
    (hsource : sourceDomain a q) (m : ℕ) :
    ‖(a * q) * q ^ m‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hpow : ‖q‖ ^ m ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  calc
    ‖a * q‖ * ‖q‖ ^ m ≤ ‖a * q‖ * 1 :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg (a * q))
    _ = ‖a * q‖ := by ring
    _ < 1 := norm_aq_lt_one a q hsource

/-- The q-binomial theorem evaluates each column. -/
theorem column_eq (a b q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm a b q n m) =
      Entry_1_4_6.eulerParameterTerm q (-b) m *
        qBinomialSeries 0 (q ^ 2) ((a * q) * q ^ m) := by
  calc
    (∑' n : ℕ, doubleTerm a b q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q (-b) m *
            qBinomialTerm 0 (q ^ 2) ((a * q) * q ^ m) n :=
      tsum_congr fun n => doubleTerm_eq_columnTerm a b q n m
    _ = Entry_1_4_6.eulerParameterTerm q (-b) m *
          qBinomialSeries 0 (q ^ 2) ((a * q) * q ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]

/-- Euler's coefficient at an even index has the first printed monomial. -/
theorem eulerParameterTerm_even (b q : ℂ) (m : ℕ) :
    Entry_1_4_6.eulerParameterTerm q (-b) (2 * m) =
      b ^ (2 * m) * q ^ (2 * m ^ 2 + m) /
        RNotes.Upstream.finiteQPoch q q (2 * m) := by
  have htri2 := RNotesQseries.two_mul_triangular (2 * m)
  have htri :
      RNotesQseries.triangular (2 * m) = 2 * m ^ 2 + m := by
    rw [show (2 * m) * (2 * m + 1) = 2 * (2 * m ^ 2 + m) by ring] at htri2
    omega
  unfold Entry_1_4_6.eulerParameterTerm
  rw [htri, show (-b) ^ (2 * m) = b ^ (2 * m) by
    rw [show -b = (-1 : ℂ) * b by ring, mul_pow, pow_mul]
    simp]

/-- Euler's coefficient at an odd index is the negative second monomial. -/
theorem eulerParameterTerm_odd (b q : ℂ) (m : ℕ) :
    Entry_1_4_6.eulerParameterTerm q (-b) (2 * m + 1) =
      -(b ^ (2 * m + 1) * q ^ (2 * m ^ 2 + 3 * m + 1) /
        RNotes.Upstream.finiteQPoch q q (2 * m + 1)) := by
  have htri2 := RNotesQseries.two_mul_triangular (2 * m + 1)
  have htri :
      RNotesQseries.triangular (2 * m + 1) =
        2 * m ^ 2 + 3 * m + 1 := by
    rw [show (2 * m + 1) * (2 * m + 1 + 1) =
      2 * (2 * m ^ 2 + 3 * m + 1) by ring] at htri2
    omega
  unfold Entry_1_4_6.eulerParameterTerm
  rw [htri, show (-b) ^ (2 * m + 1) = -(b ^ (2 * m + 1)) by
    rw [show -b = (-1 : ℂ) * b by ring, mul_pow]
    simp [pow_add, pow_mul]]
  ring

/-- Multiplying an even column by the first product gives its source term. -/
theorem firstProduct_mul_evenColumn (a b q : ℂ) (m : ℕ)
    (hsource : sourceDomain a q) :
    qPochhammerInfinity (a * q) (q ^ 2) *
        (∑' n : ℕ, doubleTerm a b q n (2 * m)) =
      firstRightTerm a b q m := by
  have hq2 := Heine.norm_sq_lt_one q hsource.1
  let z : ℂ := (a * q) * q ^ (2 * m)
  have hz : ‖z‖ < 1 := norm_columnArgument_lt_one a q hsource (2 * m)
  have hbinomial :=
    qBinomialTheorem_crossMultiplied 0 (q ^ 2) z hq2 hz
  have hzero : qPochhammerInfinity (0 * z) (q ^ 2) = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hbinomial
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * q) (q ^ 2) hq2 m
  have hzParameter : (a * q) * (q ^ 2) ^ m = z := by
    dsimp [z]
    rw [← pow_mul]
  rw [hzParameter] at hsplit
  rw [column_eq, hsplit, eulerParameterTerm_even]
  calc
    RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) m *
          qPochhammerInfinity z (q ^ 2) *
          (b ^ (2 * m) * q ^ (2 * m ^ 2 + m) /
            RNotes.Upstream.finiteQPoch q q (2 * m) *
            qBinomialSeries 0 (q ^ 2) z) =
        RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) m *
          (b ^ (2 * m) * q ^ (2 * m ^ 2 + m) /
            RNotes.Upstream.finiteQPoch q q (2 * m)) *
          (qPochhammerInfinity z (q ^ 2) *
            qBinomialSeries 0 (q ^ 2) z) := by ring
    _ = RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) m *
          (b ^ (2 * m) * q ^ (2 * m ^ 2 + m) /
            RNotes.Upstream.finiteQPoch q q (2 * m)) := by
      rw [hbinomial, mul_one]
    _ = firstRightTerm a b q m := by
      unfold firstRightTerm
      ring

/-- Multiplying an odd column by the second product gives minus its term. -/
theorem secondProduct_mul_oddColumn (a b q : ℂ) (m : ℕ)
    (hsource : sourceDomain a q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        (∑' n : ℕ, doubleTerm a b q n (2 * m + 1)) =
      -secondRightTerm a b q m := by
  have hq2 := Heine.norm_sq_lt_one q hsource.1
  let z : ℂ := (a * q) * q ^ (2 * m + 1)
  have hz : ‖z‖ < 1 :=
    norm_columnArgument_lt_one a q hsource (2 * m + 1)
  have hbinomial :=
    qBinomialTheorem_crossMultiplied 0 (q ^ 2) z hq2 hz
  have hzero : qPochhammerInfinity (0 * z) (q ^ 2) = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hbinomial
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (a * q ^ 2) (q ^ 2) hq2 m
  have hzParameter : (a * q ^ 2) * (q ^ 2) ^ m = z := by
    dsimp [z]
    rw [← pow_mul]
    ring
  rw [hzParameter] at hsplit
  rw [column_eq, hsplit, eulerParameterTerm_odd]
  calc
    RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          qPochhammerInfinity z (q ^ 2) *
          (-(b ^ (2 * m + 1) * q ^ (2 * m ^ 2 + 3 * m + 1) /
              RNotes.Upstream.finiteQPoch q q (2 * m + 1)) *
            qBinomialSeries 0 (q ^ 2) z) =
        -(RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          (b ^ (2 * m + 1) * q ^ (2 * m ^ 2 + 3 * m + 1) /
            RNotes.Upstream.finiteQPoch q q (2 * m + 1)) *
          (qPochhammerInfinity z (q ^ 2) *
            qBinomialSeries 0 (q ^ 2) z)) := by ring
    _ = -(RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          (b ^ (2 * m + 1) * q ^ (2 * m ^ 2 + 3 * m + 1) /
            RNotes.Upstream.finiteQPoch q q (2 * m + 1))) := by
      rw [hbinomial, mul_one]
    _ = -secondRightTerm a b q m := by
      unfold secondRightTerm
      ring

/-- Explicit even-column evaluation. -/
theorem evenColumn_eq (a b q : ℂ) (m : ℕ)
    (hsource : sourceDomain a q) :
    (∑' n : ℕ, doubleTerm a b q n (2 * m)) =
      firstRightTerm a b q m /
        qPochhammerInfinity (a * q) (q ^ 2) := by
  apply (eq_div_iff (correctedProducts_ne_zero a q hsource).1).2
  simpa [mul_comm] using firstProduct_mul_evenColumn a b q m hsource

/-- Explicit odd-column evaluation. -/
theorem oddColumn_eq (a b q : ℂ) (m : ℕ)
    (hsource : sourceDomain a q) :
    (∑' n : ℕ, doubleTerm a b q n (2 * m + 1)) =
      -(secondRightTerm a b q m /
        qPochhammerInfinity (a * q ^ 2) (q ^ 2)) := by
  rw [← neg_div]
  apply (eq_div_iff (correctedProducts_ne_zero a q hsource).2).2
  simpa [mul_comm] using secondProduct_mul_oddColumn a b q m hsource

/-! ## Corrected identity -/

/-- The denominator-free continuation satisfies the two-branch identity of
Entry 1.4.13 for every complex `b`.  Euler expansion evaluates rows, Fubini
interchanges the indices, q-binomial evaluation handles columns, and the
even/odd split yields the two printed right series.  This is a repair proof,
not a certification of the source's limiting derivation. -/
theorem correctedIdentity (a b q : ℂ)
    (hsource : sourceDomain a q) :
    correctedStatement a b q := by
  have hdouble := doubleTerm_summable a b q hsource
  have hcolumns :
      Summable (fun m : ℕ => ∑' n : ℕ, doubleTerm a b q n m) :=
    hdouble.prod_symm.prod
  have heven :
      Summable (fun m : ℕ => ∑' n : ℕ, doubleTerm a b q n (2 * m)) :=
    hcolumns.comp_injective (fun _ _ h => by omega)
  have hodd :
      Summable (fun m : ℕ =>
        ∑' n : ℕ, doubleTerm a b q n (2 * m + 1)) :=
    hcolumns.comp_injective (fun _ _ h => by omega)
  have hparity :=
    tsum_even_add_odd
      (f := fun m : ℕ => ∑' n : ℕ, doubleTerm a b q n m) heven hodd
  rw [correctedStatement, extendedLeftSeries]
  calc
    (∑' n : ℕ, extendedLeftTerm a b q n) =
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b q n m :=
      tsum_congr fun n => (row_eq_extendedLeftTerm a b q n hsource).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, doubleTerm a b q n m :=
      hdouble.tsum_comm.symm
    _ = (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b q n (2 * m)) +
          ∑' m : ℕ, ∑' n : ℕ, doubleTerm a b q n (2 * m + 1) :=
      hparity.symm
    _ = (∑' m : ℕ,
          firstRightTerm a b q m /
            qPochhammerInfinity (a * q) (q ^ 2)) +
        ∑' m : ℕ,
          -(secondRightTerm a b q m /
            qPochhammerInfinity (a * q ^ 2) (q ^ 2)) := by
      rw [tsum_congr fun m => evenColumn_eq a b q m hsource,
        tsum_congr fun m => oddColumn_eq a b q m hsource]
    _ = firstRightSeries a b q /
          qPochhammerInfinity (a * q) (q ^ 2) -
        secondRightSeries a b q /
          qPochhammerInfinity (a * q ^ 2) (q ^ 2) := by
      rw [firstRightSeries, secondRightSeries,
        tsum_div_const, tsum_neg, tsum_div_const]
      ring

/-- The quotient-free algebraic consequence of `correctedIdentity`, obtained
by clearing the two `a`-dependent products, which are nonzero on
`sourceDomain`.  It registers the cross-multiplied proof role for the repaired
formula. -/
theorem crossMultiplied (a b q : ℂ)
    (hsource : sourceDomain a q) :
    crossMultipliedStatement a b q := by
  have hcorrected := correctedIdentity a b q hsource
  have hproducts := correctedProducts_ne_zero a q hsource
  rw [correctedStatement] at hcorrected
  rw [crossMultipliedStatement, hcorrected]
  field_simp [hproducts.1, hproducts.2]

/-! ## Recovery of the literal source statement -/

/-- The source denominator family makes (b*q;q)_infinity nonzero. -/
theorem sourceProduct_ne_zero (b q : ℂ) (hq : ‖q‖ < 1)
    (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (b * q) q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hden

/-- Finite-prefix cancellation identifies a literal term with its
continued counterpart on the regular locus. -/
theorem sourceProduct_mul_leftTerm (a b q : ℂ) (m : ℕ)
    (hsource : sourceDomain a q) (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (b * q) q * leftTerm a b q m =
      extendedLeftTerm a b q m := by
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (b * q) q hsource.1 m
  have hparameter : (b * q) * q ^ m = b * q ^ (m + 1) := by
    rw [pow_succ']
    ring
  rw [hparameter] at hsplit
  rw [hsplit]
  have hEuler :=
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (Heine.norm_sq_lt_one q hsource.1) m
  unfold leftTerm extendedLeftTerm
  field_simp [hden m, hEuler]

/-- On the explicit regular locus, finite-prefix factorization identifies the
continued left series with `(b*q;q)_infinity` times the literal source-left
series.  This theorem is the precise bridge from the repair lane back to the
printed notation. -/
theorem relationToSource (a b q : ℂ)
    (hsource : sourceDomain a q) (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (b * q) q * leftSeries a b q =
      extendedLeftSeries a b q := by
  rw [leftSeries, extendedLeftSeries, ← tsum_mul_left]
  exact tsum_congr fun m =>
    sourceProduct_mul_leftTerm a b q m hsource hden

/-- The literal quotient formula of Entry 1.4.13 on its explicit regular
locus.  It combines the corrected identity with finite-prefix cancellation
and nonvanishing of all three outside products, thereby supplying the minimal
domain-strengthened source theorem. -/
theorem regularLocusIdentity (a b q : ℂ)
    (hsource : sourceDomain a q) (hden : DenominatorAdmissible b q) :
    statement a b q := by
  have hcorrected := correctedIdentity a b q hsource
  have hbridge := relationToSource a b q hsource hden
  have hB := sourceProduct_ne_zero b q hsource.1 hden
  have hproducts := correctedProducts_ne_zero a q hsource
  have hleft :
      leftSeries a b q =
        extendedLeftSeries a b q / qPochhammerInfinity (b * q) q := by
    apply (eq_div_iff hB).2
    simpa [mul_comm] using hbridge
  rw [correctedStatement] at hcorrected
  rw [statement, hleft, hcorrected]
  field_simp [hB, hproducts.1, hproducts.2]

end RNotes.PartII.Chapter01.Entry_1_4_13


