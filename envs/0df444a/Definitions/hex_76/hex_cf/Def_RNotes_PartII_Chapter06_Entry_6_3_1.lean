-- Prove2me | Definitions.hex_76.hex_cf.Def_RNotes_PartII_Chapter06_Entry_6_3_1
-- name    : RNotes_PartII_Chapter06_Entry_6_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:00:02.785162+00:00
-- url     : https://prove2.me/theorems/76cf5548-d5fa-5a81-a462-7cd73b970740
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_1
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_1 of the rnote repository at ff7e780a.

import Definitions.hex_f5.hex_e2.Def_RNotes_PartII_Chapter06_Entry_6_3_1_Fubini

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.3.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.3.1,
printed page 115 and notebook page 40, records for `a != 0` and arbitrary `b`

```text
 sum n>=0 q^n / ((-a*q;q)_n (-b*q;q)_n)
   = 1 / ((-a*q;q)_infinity (-b*q;q)_infinity)
       * sum m>=0 (-1)^(m+1) a^(-m-1) b^m q^(m(m+1)/2)
     + (1 + 1/a)
       * sum m>=0 (-1)^m a^(-m) b^m q^(m(m+1)/2) / (-b*q;q)_m.
```

The printed parameter domain does not exclude zeros of either finite lower
q-Pochhammer.  We therefore prove a product-tail continuation for arbitrary
`b`, recover the literal quotient identity on the explicit regular locus,
and exhibit poles allowed by the printed hypotheses.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_1

open RNotes
open scoped BigOperators

/-- The chapter convention `|q| < 1`. -/
def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- Exactly the parameter restrictions stated with Entry 6.3.1. -/
def printedDomain (a _b q : ℂ) : Prop :=
  chapterDomain q ∧ a ≠ 0

/-- Regularity of one finite q-Pochhammer denominator family. -/
def DenominatorAdmissible (x q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch x q n ≠ 0

/-- Both denominator families displayed in the source avoid finite poles. -/
def LiteralAdmissible (a b q : ℂ) : Prop :=
  DenominatorAdmissible (-a * q) q ∧
    DenominatorAdmissible (-b * q) q

/-- The source's literal left summand. -/
noncomputable def literalLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  q ^ n /
    (RNotes.Upstream.finiteQPoch (-a * q) q n *
      RNotes.Upstream.finiteQPoch (-b * q) q n)

noncomputable def literalLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a b q n

/-- The first partial-theta summand, which has no finite denominator. -/
noncomputable def firstTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  Entry_6_3_1_Fubini.firstTerm a b q m

noncomputable def firstSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, firstTerm a b q m

/-- The second partial-theta summand in literal quotient notation. -/
noncomputable def literalSecondTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * a⁻¹ ^ m * b ^ m *
    q ^ RNotesQseries.triangular m /
      RNotes.Upstream.finiteQPoch (-b * q) q m

noncomputable def literalSecondSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, literalSecondTerm a b q m

/-- Entry 6.3.1 exactly as printed. -/
noncomputable def literalStatement (a b q : ℂ) : Prop :=
  literalLeftSeries a b q =
    1 / (qPochhammerInfinity (-a * q) q *
      qPochhammerInfinity (-b * q) q) * firstSeries a b q +
    (1 + a⁻¹) * literalSecondSeries a b q

/-- The pole-safe product-tail statement proved by coefficient recurrence
and absolute double-series regrouping. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  Entry_6_3_1_Fubini.correctedStatement a b q

/-- The corrected identity holds on the full printed parameter domain. -/
theorem correctedIdentity (a b q : ℂ) (h : printedDomain a b q) :
    correctedStatement a b q := by
  exact Entry_6_3_1_Fubini.correctedIdentity a b q h.1 h.2

/-! ## Bridges to the printed quotient notation -/

/-- Multiplying the literal left series by both infinite products absorbs
both finite denominators. -/
theorem products_mul_literalLeftSeries (a b q : ℂ)
    (hq : chapterDomain q) (h : LiteralAdmissible a b q) :
    (qPochhammerInfinity (-a * q) q *
        qPochhammerInfinity (-b * q) q) * literalLeftSeries a b q =
      Entry_6_3_1_Fubini.leftCorrectedSeries a b q := by
  rw [literalLeftSeries, Entry_6_3_1_Fubini.leftCorrectedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hasplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) q hq n
  have hbsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-b * q) q hq n
  have haN : RNotes.Upstream.finiteQPoch (-(a * q)) q n ≠ 0 := by
    simpa only [neg_mul] using h.1 n
  have hbN : RNotes.Upstream.finiteQPoch (-(q * b)) q n ≠ 0 := by
    rw [show -(q * b) = -b * q by ring]
    exact h.2 n
  rw [hasplit, hbsplit]
  unfold literalLeftTerm Entry_6_3_1_Fubini.leftCorrectedTerm Entry_6_3_1_Coefficients.shiftedTail
  field_simp [haN, hbN]

/-- Multiplication by the `b`-product absorbs the second printed finite
denominator. -/
theorem bProduct_mul_literalSecondSeries (a b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible (-b * q) q) :
    qPochhammerInfinity (-b * q) q * literalSecondSeries a b q =
      Entry_6_3_1_Fubini.secondCorrectedSeries a b q := by
  rw [literalSecondSeries, Entry_6_3_1_Fubini.secondCorrectedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro m
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-b * q) q hq m
  have hbM : RNotes.Upstream.finiteQPoch (-(b * q)) q m ≠ 0 := by
    simpa only [neg_mul] using hb m
  rw [hsplit]
  unfold literalSecondTerm Entry_6_3_1_Fubini.secondCorrectedTerm Entry_6_3_1_Coefficients.shiftedTail
  field_simp [hbM]

/-- Finite admissibility gives nonvanishing of both outside products. -/
theorem literalProducts_ne_zero (a b q : ℂ)
    (hq : chapterDomain q) (h : LiteralAdmissible a b q) :
    qPochhammerInfinity (-a * q) q ≠ 0 ∧
      qPochhammerInfinity (-b * q) q ≠ 0 := by
  exact ⟨qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-a * q) q hq h.1,
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q) q hq h.2⟩

/-- On the regular locus, the corrected theorem is exactly the identity
printed by Andrews and Berndt. -/
theorem regularLocusIdentity (a b q : ℂ) (hdom : printedDomain a b q)
    (hreg : LiteralAdmissible a b q) :
    literalStatement a b q := by
  obtain ⟨haInf, hbInf⟩ := literalProducts_ne_zero a b q hdom.1 hreg
  have hprod : qPochhammerInfinity (-a * q) q *
      qPochhammerInfinity (-b * q) q ≠ 0 := mul_ne_zero haInf hbInf
  have hleft := products_mul_literalLeftSeries a b q hdom.1 hreg
  have hsecond := bProduct_mul_literalSecondSeries a b q hdom.1 hreg.2
  have hcorrected := correctedIdentity a b q hdom
  rw [correctedStatement, Entry_6_3_1_Fubini.correctedStatement] at hcorrected
  rw [literalStatement]
  apply mul_left_cancel₀ hprod
  calc
    (qPochhammerInfinity (-a * q) q *
        qPochhammerInfinity (-b * q) q) * literalLeftSeries a b q =
      Entry_6_3_1_Fubini.leftCorrectedSeries a b q := hleft
    _ = Entry_6_3_1_Fubini.firstSeries a b q +
        (1 + a⁻¹) * Entry_6_3_1_Coefficients.shiftedTail a q 0 *
          Entry_6_3_1_Fubini.secondCorrectedSeries a b q := hcorrected
    _ = firstSeries a b q +
        (1 + a⁻¹) * qPochhammerInfinity (-a * q) q *
          (qPochhammerInfinity (-b * q) q *
            literalSecondSeries a b q) := by
      rw [hsecond]
      simp only [firstSeries, firstTerm, Entry_6_3_1_Fubini.firstSeries,
        Entry_6_3_1_Coefficients.shiftedTail, pow_zero, mul_one]
    _ = (qPochhammerInfinity (-a * q) q *
          qPochhammerInfinity (-b * q) q) *
        (1 / (qPochhammerInfinity (-a * q) q *
            qPochhammerInfinity (-b * q) q) * firstSeries a b q +
          (1 + a⁻¹) * literalSecondSeries a b q) := by
      have haInf' : qPochhammerInfinity (-(a * q)) q ≠ 0 := by
        simpa only [neg_mul] using haInf
      have hbInf' : qPochhammerInfinity (-(q * b)) q ≠ 0 := by
        rw [show -(q * b) = -b * q by ring]
        exact hbInf
      field_simp [hprod, haInf, hbInf, haInf', hbInf']

/-- The two bridge equalities state precisely how the corrected formula
extends the source across its finite-product poles. -/
theorem relationToSource (a b q : ℂ) (hdom : printedDomain a b q)
    (hreg : LiteralAdmissible a b q) :
    (qPochhammerInfinity (-a * q) q *
        qPochhammerInfinity (-b * q) q) * literalLeftSeries a b q =
        Entry_6_3_1_Fubini.leftCorrectedSeries a b q ∧
      qPochhammerInfinity (-b * q) q * literalSecondSeries a b q =
        Entry_6_3_1_Fubini.secondCorrectedSeries a b q := by
  exact ⟨products_mul_literalLeftSeries a b q hdom.1 hreg,
    bProduct_mul_literalSecondSeries a b q hdom.1 hreg.2⟩

/-! ## Failure of the printed parameter domain -/

/-- At `q=1/2`, the allowed value `a=-2` makes `(-a*q;q)_1` vanish. -/
theorem printedDomain_allows_a_pole :
    printedDomain (-2) 1 (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible (-2) 1 (1 / 2 : ℂ) := by
  constructor
  · constructor
    · norm_num [chapterDomain, Complex.norm_real]
    · norm_num
  · intro h
    have hbad := h.1 1
    norm_num [DenominatorAdmissible, RNotes.Upstream.finiteQPoch] at hbad

/-- At the same base, the allowed value `b=-2` makes the second denominator
family vanish. -/
theorem printedDomain_allows_b_pole :
    printedDomain 1 (-2) (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible 1 (-2) (1 / 2 : ℂ) := by
  constructor
  · constructor
    · norm_num [chapterDomain, Complex.norm_real]
    · norm_num
  · intro h
    have hbad := h.2 1
    norm_num [DenominatorAdmissible, RNotes.Upstream.finiteQPoch] at hbad

/-- Thus the ordinary quotient reading is not defined throughout the domain
claimed in the source, although the product-tail continuation is. -/
theorem printedDomain_has_literal_failures :
    (printedDomain (-2) 1 (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible (-2) 1 (1 / 2 : ℂ)) ∧
      (printedDomain 1 (-2) (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible 1 (-2) (1 / 2 : ℂ)) := by
  exact ⟨printedDomain_allows_a_pole, printedDomain_allows_b_pole⟩

end RNotes.PartII.Chapter06.Entry_6_3_1


