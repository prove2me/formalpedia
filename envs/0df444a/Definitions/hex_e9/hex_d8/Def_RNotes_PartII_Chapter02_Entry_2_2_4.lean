-- Prove2me | Definitions.hex_e9.hex_d8.Def_RNotes_PartII_Chapter02_Entry_2_2_4
-- name    : RNotes_PartII_Chapter02_Entry_2_2_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:14:40.665324+00:00
-- url     : https://prove2.me/theorems/e9d89f16-01c3-52e9-910a-cc81c7dbb4c5
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.Entry_2_2_4
-- statement:
--   Support module `RNotes.PartII.Chapter02.Entry_2_2_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.Entry_2_2_4 of the rnote repository at 10f18208.

import Definitions.hex_cd.hex_1e.Def_RNotes_PartII_Chapter02_Entry_2_2_3
import Definitions.hex_b4.hex_af.Def_RNotes_PartII_Chapter01_Entry_1_7_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 2.2.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 2.2.4,
printed page 46 and notebook page 42, records

    sum n>=0 a^n q^(n(n+1)/2) / ((q;q)_n (-bq;q)_n)
      = (-aq;q)_infinity
          sum n>=0 (-1)^n (ab)^n q^(n(3n+1)/2)
            / ((q;q)_n (-aq;q)_n (-bq;q)_n).

The book obtains this formula by letting the first parameter in Entry 2.2.3
tend to zero and then renaming the other two parameters.  Our corrected
theorem makes that limiting instruction literal: Entry 2.2.3 was proved as a
polynomial continuation valid at the zero parameter, so specialization gives
the present identity immediately.

The source says that `a` and `b` are arbitrary, although either finite lower
q-Pochhammer can vanish.  We therefore keep the literal quotient statement
on its regular locus and use shifted infinite-product tails for the corrected
arbitrary-parameter theorem.  A finite Gaussian identity records the
elementary coefficient mechanism behind the specialization.
-/

namespace RNotes.PartII.Chapter02.Entry_2_2_4

open RNotes
open scoped BigOperators

/-! ## Source domain and literal series -/

/-- The standing Chapter 2 assumption `|q| < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  RNotes.PartII.Chapter02.Entry_2_2_3.chapterDomain q

/-- The printed statement imposes no restriction on its two parameters. -/
def printedDomain (_a _b q : ℂ) : Prop :=
  chapterDomain q

/-- Regularity of one family of finite q-Pochhammer denominators. -/
def DenominatorAdmissible (x q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch x q n ≠ 0

/-- The ordinary quotient semantics of the display requires both
parameter-dependent denominator families to be nonzero.  The Euler factors
`(q;q)_n` are automatically nonzero under `|q|<1`. -/
def LiteralAdmissible (a b q : ℂ) : Prop :=
  DenominatorAdmissible (-a * q) q ∧
    DenominatorAdmissible (-b * q) q

/-- Ramanujan's exponent `n(3n+1)/2`, written as the backward triangular
number plus `n^2+n`.  This normalization is the one produced directly by
the homogeneous numerator in Entry 2.2.3. -/
def sourceExponent (n : ℕ) : ℕ :=
  Chapter01.Entry_1_6_1.backwardTriangular n + (n ^ 2 + n)

/-- The normalized exponent is exactly the source's printed
`n(3n+1)/2`.  The proof first certifies that the numerator is even, then
compares the doubled expressions using the forward/backward triangular
identities. -/
theorem sourceExponent_eq_printed (n : ℕ) :
    sourceExponent n = n * (3 * n + 1) / 2 := by
  have heven : 2 ∣ n * (3 * n + 1) := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · subst n
      refine ⟨k * (3 * (2 * k) + 1), ?_⟩
      ring
    · subst n
      refine ⟨(2 * k + 1) * (3 * k + 2), ?_⟩
      ring
  have hprinted :
      2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) :=
    Nat.mul_div_cancel' heven
  have hback := Chapter01.Entry_1_6_1.backwardTriangular_add n
  have htri := RNotesQseries.two_mul_triangular n
  unfold sourceExponent
  nlinarith

/-- The left summand exactly as printed in Entry 2.2.4. -/
noncomputable def literalLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (-b * q) q n)

/-- The source's literal left series. -/
noncomputable def literalLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a b q n

/-- The right summand exactly as printed, including the sign and both
parameter-dependent finite denominators. -/
noncomputable def literalRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (a * b) ^ n * q ^ sourceExponent n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (-a * q) q n *
      RNotes.Upstream.finiteQPoch (-b * q) q n)

/-- The source's literal right series. -/
noncomputable def literalRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q n

/-- The Andrews--Berndt display with the outside factor
`(-a*q;q)_infinity` retained. -/
noncomputable def literalStatement (a b q : ℂ) : Prop :=
  literalLeftSeries a b q =
    qPochhammerInfinity (-a * q) q * literalRightSeries a b q

/-! ## Elementary finite specialization -/

/-- At zero first scale, the homogeneous product together with its forward
triangular power is the monomial `x^n q^(n^2)`.  This is the exponent
normalization needed to read the finite 2.2.3 slice as a coefficient identity
for Entry 2.2.4. -/
theorem scaledFinitePoch_zero_mul_triangular (x q : ℂ) (n : ℕ) :
    Chapter01.Entry_1_3_2.scaledFinitePoch 0 x q n *
        q ^ RNotesQseries.triangular n =
      x ^ n * q ^ (n ^ 2) := by
  rw [Chapter01.Entry_1_7_2.scaledFinitePoch_zero_left]
  have htri := RNotesQseries.two_mul_triangular n
  have hnle : n ≤ RNotesQseries.triangular n := by
    cases n with
    | zero => simp
    | succ n =>
        rw [RNotesQseries.triangular_succ]
        omega
  have hexp :
      (RNotesQseries.triangular n - n) +
          RNotesQseries.triangular n = n ^ 2 := by
    have hsub :
        RNotesQseries.triangular n - n + n =
          RNotesQseries.triangular n :=
      Nat.sub_add_cancel hnle
    nlinarith [htri]
  calc
    x ^ n * q ^ (RNotesQseries.triangular n - n) *
          q ^ RNotesQseries.triangular n =
        x ^ n *
          (q ^ (RNotesQseries.triangular n - n) *
            q ^ RNotesQseries.triangular n) := by ring
    _ = x ^ n * q ^ ((RNotesQseries.triangular n - n) +
          RNotesQseries.triangular n) := by rw [pow_add]
    _ = x ^ n * q ^ (n ^ 2) := by rw [hexp]

/-- The finite coefficient certificate inherited from the polynomial
confluent Sears identity.  It uses no convergence, division, or nonvanishing
hypothesis and is valid at every complex base, including roots of unity. -/
theorem finiteCoefficientCertificate (b q : ℂ) (k : ℕ) :
    (∑ n ∈ Finset.range (k + 1),
      RNotes.Upstream.gaussianBinomial q k n *
        (-b) ^ n * q ^ (n ^ 2) *
        RNotes.Upstream.finiteQPoch
          (-b * q ^ (n + 1)) q (k - n)) = 1 := by
  have h :=
    FiniteConfluentSears.finite_entry_2_2_3_slice
      (0 : ℂ) 1 b q k
  have h' :
      (∑ n ∈ Finset.range (k + 1),
        RNotes.Upstream.gaussianBinomial q k n *
          Chapter01.Entry_1_3_2.scaledFinitePoch 0 (-b) q n *
          q ^ RNotesQseries.triangular n *
          RNotes.Upstream.finiteQPoch
            (-b * q ^ (n + 1)) q (k - n)) = 1 := by
    simpa only [zero_mul, one_mul, mul_one, neg_mul, one_pow,
      Chapter01.Entry_1_4_6.scaledFinitePoch_zero_second] using h.symm
  rw [← h']
  apply Finset.sum_congr rfl
  intro n _hn
  have hnormalize :=
    scaledFinitePoch_zero_mul_triangular (-b) q n
  calc
    RNotes.Upstream.gaussianBinomial q k n *
          (-b) ^ n * q ^ (n ^ 2) *
          RNotes.Upstream.finiteQPoch
            (-b * q ^ (n + 1)) q (k - n) =
        RNotes.Upstream.gaussianBinomial q k n *
          (Chapter01.Entry_1_3_2.scaledFinitePoch 0 (-b) q n *
            q ^ RNotesQseries.triangular n) *
          RNotes.Upstream.finiteQPoch
            (-b * q ^ (n + 1)) q (k - n) := by
      rw [hnormalize]
      ring
    _ = RNotes.Upstream.gaussianBinomial q k n *
          Chapter01.Entry_1_3_2.scaledFinitePoch 0 (-b) q n *
          q ^ RNotesQseries.triangular n *
          RNotes.Upstream.finiteQPoch
            (-b * q ^ (n + 1)) q (k - n) := by ring

/-! ## Arbitrary-parameter continuation -/

/-- The corrected left term is exactly the zero-parameter specialization of
the shifted-tail term in Entry 2.2.3. -/
noncomputable def leftCorrectedTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.PartII.Chapter02.Entry_2_2_3.leftExtendedTerm 0 a b q n

/-- The corrected left series absorbs `(-b*q;q)_n` into a shifted infinite
tail, so it remains meaningful when a printed denominator vanishes. -/
noncomputable def leftCorrectedSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftCorrectedTerm a b q n

/-- The corrected right term is the corresponding zero-parameter
specialization of Entry 2.2.3's polynomial continuation. -/
noncomputable def rightCorrectedTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.PartII.Chapter02.Entry_2_2_3.rightExtendedTerm 0 a b q n

/-- The corrected right series absorbs both finite lower q-Pochhammers into
shifted infinite tails. -/
noncomputable def rightCorrectedSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightCorrectedTerm a b q n

/-- The pole-safe statement furnished by the zero-parameter specialization. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  leftCorrectedSeries a b q = rightCorrectedSeries a b q

/-- Entry 2.2.4 follows by evaluating the arbitrary-parameter continuation
of Entry 2.2.3 at `(0,a,b)`.  This makes the book's limiting instruction a
direct specialization rather than a new analytic limit argument. -/
theorem correctedIdentity (a b q : ℂ) (hq : chapterDomain q) :
    correctedStatement a b q := by
  first | exact RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq
        | (have hsimpa_aux := RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq; simp only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq; simp only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta correctedStatement; simpa only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] using RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq)
        | (delta leftCorrectedSeries; simpa only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] using RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq)
        | (delta rightCorrectedSeries; simpa only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] using RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq)
        | (delta leftCorrectedTerm; simpa only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] using RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq)
        | (delta rightCorrectedTerm; simpa only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] using RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq)
        | (delta chapterDomain; simpa only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] using RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq)
        | simpa only [correctedStatement, leftCorrectedSeries, rightCorrectedSeries, leftCorrectedTerm, rightCorrectedTerm, chapterDomain] using RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity 0 a b q hq

/-! ## Bridges back to the printed quotient notation -/

/-- Multiplication by `(-b*q;q)_infinity` absorbs the finite denominator in
the literal left series and yields the corrected shifted-tail series. -/
theorem bProduct_mul_literalLeftSeries (a b q : ℂ)
    (hq : chapterDomain q)
    (hb : DenominatorAdmissible (-b * q) q) :
    qPochhammerInfinity (-b * q) q * literalLeftSeries a b q =
      leftCorrectedSeries a b q := by
  rw [literalLeftSeries, leftCorrectedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-b * q) q hq n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hb' : RNotes.Upstream.finiteQPoch (-(b * q)) q n ≠ 0 := by
    simpa only [neg_mul] using hb n
  rw [hsplit]
  unfold literalLeftTerm leftCorrectedTerm
    RNotes.PartII.Chapter02.Entry_2_2_3.leftExtendedTerm
    RNotes.PartII.Chapter02.Entry_2_2_3.leftNumerator
  rw [zero_mul, Chapter01.Entry_1_4_6.scaledFinitePoch_zero_second]
  field_simp [hEuler, hb']

/-- The source exponent equals the backward-triangular exponent from the
homogeneous product plus the quadratic exponent in Entry 2.2.3. -/
theorem sourceExponent_eq (n : ℕ) :
    sourceExponent n =
      Chapter01.Entry_1_6_1.backwardTriangular n + (n ^ 2 + n) := by
  rfl

/-- Multiplication by both lower infinite products absorbs the two finite
denominators in the literal right series. -/
theorem abProducts_mul_literalRightSeries (a b q : ℂ)
    (hq : chapterDomain q)
    (ha : DenominatorAdmissible (-a * q) q)
    (hb : DenominatorAdmissible (-b * q) q) :
    (qPochhammerInfinity (-a * q) q *
        qPochhammerInfinity (-b * q) q) *
        literalRightSeries a b q =
      rightCorrectedSeries a b q := by
  rw [literalRightSeries, rightCorrectedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hasplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-a * q) q hq n
  have hbsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-b * q) q hq n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have ha' : RNotes.Upstream.finiteQPoch (-(a * q)) q n ≠ 0 := by
    simpa only [neg_mul] using ha n
  have hb' : RNotes.Upstream.finiteQPoch (-(b * q)) q n ≠ 0 := by
    simpa only [neg_mul] using hb n
  have hb'' : RNotes.Upstream.finiteQPoch (-(q * b)) q n ≠ 0 := by
    rw [show -(q * b) = -b * q by ring]
    exact hb n
  rw [hasplit, hbsplit]
  unfold literalRightTerm rightCorrectedTerm
    RNotes.PartII.Chapter02.Entry_2_2_3.rightExtendedTerm
  rw [RNotes.PartII.Chapter02.Entry_2_2_3.rightNumerator,
    Chapter01.Entry_1_7_2.scaledFinitePoch_zero_left]
  have hback :
      RNotesQseries.triangular n - n =
        Chapter01.Entry_1_6_1.backwardTriangular n := by
    have h := Chapter01.Entry_1_6_1.backwardTriangular_add n
    omega
  have hsign :
      (-1 : ℂ) ^ n * (a * b) ^ n = (-(a * b)) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [sourceExponent, pow_add, hback, hsign]
  field_simp [hEuler, ha', hb', hb'']

/-- On the regular locus, the corrected specialization implies exactly the
display printed by Andrews and Berndt.  Only the common `(-b*q;q)_infinity`
factor is cancelled, and its nonvanishing follows from finite admissibility. -/
theorem regularLocusIdentity (a b q : ℂ) (hq : chapterDomain q)
    (h : LiteralAdmissible a b q) :
    literalStatement a b q := by
  rcases h with ⟨ha, hb⟩
  have hbinf : qPochhammerInfinity (-b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q) q hq hb
  have hcorrected := correctedIdentity a b q hq
  rw [correctedStatement] at hcorrected
  have hleft := bProduct_mul_literalLeftSeries a b q hq hb
  have hright := abProducts_mul_literalRightSeries a b q hq ha hb
  rw [literalStatement]
  apply mul_left_cancel₀ hbinf
  calc
    qPochhammerInfinity (-b * q) q * literalLeftSeries a b q =
        leftCorrectedSeries a b q := hleft
    _ = rightCorrectedSeries a b q := hcorrected
    _ = (qPochhammerInfinity (-a * q) q *
          qPochhammerInfinity (-b * q) q) *
          literalRightSeries a b q := hright.symm
    _ = qPochhammerInfinity (-b * q) q *
          (qPochhammerInfinity (-a * q) q *
            literalRightSeries a b q) := by ring

/-- These two product-tail equalities state precisely how the corrected
specialization extends the source formula across its finite-product poles. -/
theorem relationToSource (a b q : ℂ) (hq : chapterDomain q)
    (h : LiteralAdmissible a b q) :
    qPochhammerInfinity (-b * q) q * literalLeftSeries a b q =
        leftCorrectedSeries a b q ∧
      (qPochhammerInfinity (-a * q) q *
          qPochhammerInfinity (-b * q) q) *
          literalRightSeries a b q =
        rightCorrectedSeries a b q := by
  exact ⟨bProduct_mul_literalLeftSeries a b q hq h.2,
    abProducts_mul_literalRightSeries a b q hq h.1 h.2⟩

/-! ## Failure of the printed parameter domain -/

/-- At `q=1/2`, the allowed value `a=-2` makes the first
`(-a*q;q)_n` denominator vanish. -/
theorem printedDomain_allows_a_pole :
    printedDomain (-2) 1 (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible (-2) 1 (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, chapterDomain,
      RNotes.PartII.Chapter02.Entry_2_2_3.chapterDomain,
      Complex.norm_real]
  · intro h
    have hbad := h.1 1
    norm_num [DenominatorAdmissible,
      RNotes.Upstream.finiteQPoch] at hbad

/-- At the same base, the allowed value `b=-2` makes the left denominator
family vanish. -/
theorem printedDomain_allows_b_pole :
    printedDomain 1 (-2) (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible 1 (-2) (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, chapterDomain,
      RNotes.PartII.Chapter02.Entry_2_2_3.chapterDomain,
      Complex.norm_real]
  · intro h
    have hbad := h.2 1
    norm_num [DenominatorAdmissible,
      RNotes.Upstream.finiteQPoch] at hbad

/-- Thus the phrase "arbitrary complex numbers" is too broad for ordinary
quotient notation, while the corrected specialization remains valid at both
families of poles. -/
theorem printedDomain_has_literal_failures :
    (printedDomain (-2) 1 (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible (-2) 1 (1 / 2 : ℂ)) ∧
      (printedDomain 1 (-2) (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible 1 (-2) (1 / 2 : ℂ)) := by
  exact ⟨printedDomain_allows_a_pole, printedDomain_allows_b_pole⟩

end RNotes.PartII.Chapter02.Entry_2_2_4


