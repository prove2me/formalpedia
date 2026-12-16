-- Prove2me | Definitions.hex_16.hex_a5.Def_RNotes_PartII_Chapter06_Entry_6_3_2
-- name    : RNotes_PartII_Chapter06_Entry_6_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:04:59.66181+00:00
-- url     : https://prove2.me/theorems/16a5dfbc-33a0-52d3-9dda-dd2f96b82b37
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_2
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_2 of the rnote repository at ff7e780a.

import Definitions.hex_76.hex_cf.Def_RNotes_PartII_Chapter06_Entry_6_3_1
import Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.3.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.3.2,
printed pages 115--116 and notebook page 37, records for `a != 0`

```text
 sum n>=0 q^n / ((-a*q;q)_n (-q/a;q)_n)
   = (1+a) sum n>=0 a^(3*n) q^(n(3*n+1)/2)
       (1-a^2*q^(2*n+1))
     - 1 / ((-a*q;q)_infinity (-q/a;q)_infinity)
       sum n>=0 (-1)^n a^(2*n+1) q^(n(n+1)/2).
```

The source substitutes `a -> 1/a`, `b -> a` in Entry 6.3.1 and then invokes
Part I, Entry 9.4.1.  Both displayed finite denominator families can vanish
under the printed hypotheses.  We therefore compose the product-tail
continuations of Entries 6.3.1 and 9.4.1, and recover the ordinary quotient
display only on its explicit regular locus.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_2

open RNotes
open scoped BigOperators

noncomputable section

/-- The inherited chapter disk and the entry's printed restriction `a != 0`. -/
def printedDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ a ≠ 0

/-- Ordinary meaning for both displayed finite denominator families. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  Entry_6_3_1.DenominatorAdmissible (-a * q) q ∧
    Entry_6_3_1.DenominatorAdmissible (-a⁻¹ * q) q

/-- The source-left quotient summand. -/
noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  q ^ n /
    (Upstream.finiteQPoch (-a * q) q n *
      Upstream.finiteQPoch (-a⁻¹ * q) q n)

noncomputable def literalLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a q n

/-- The partial-theta branch supplied by Part I, Entry 9.4.1. -/
noncomputable abbrev partialThetaTerm := Entry_6_3_2_Auxiliary.partialThetaTerm
noncomputable abbrev partialThetaSeries := Entry_6_3_2_Auxiliary.partialThetaSeries

/-- The denominator-free theta correction in the source. -/
noncomputable def oddThetaTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n + 1) *
    q ^ RNotesQseries.triangular n

noncomputable def oddThetaSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, oddThetaTerm a q n

noncomputable def aProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q) q

noncomputable def inverseProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a⁻¹ * q) q

/-- Entry 6.3.2 in its literal ordinary-quotient presentation. -/
def literalStatement (a q : ℂ) : Prop :=
  literalLeftSeries a q =
    (1 + a) * partialThetaSeries a q -
      1 / (aProduct a q * inverseProduct a q) * oddThetaSeries a q

/-- The pole-safe source-left series after both lower products are cleared. -/
noncomputable def continuedLeftSeries (a q : ℂ) : ℂ :=
  Entry_6_3_1_Fubini.leftCorrectedSeries a⁻¹ a q

/-- Product-tail continuation of the complete displayed identity. -/
def correctedStatement (a q : ℂ) : Prop :=
  continuedLeftSeries a q =
    (1 + a) * inverseProduct a q * aProduct a q *
        partialThetaSeries a q - oddThetaSeries a q

/-! ## Algebraic normalization of the source route -/

theorem firstTerm_specialization (a q : ℂ) (n : ℕ) :
    Entry_6_3_1_Fubini.firstTerm a⁻¹ a q n = -oddThetaTerm a q n := by
  unfold Entry_6_3_1_Fubini.firstTerm oddThetaTerm
  simp only [inv_inv]
  have haPow : a ^ (n + 1) * a ^ n = a ^ (2 * n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hsign : (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n := by
    rw [pow_succ]
    ring
  calc
    (-1 : ℂ) ^ (n + 1) * a ^ (n + 1) * a ^ n *
          q ^ RNotesQseries.triangular n =
        -((-1 : ℂ) ^ n * (a ^ (n + 1) * a ^ n) *
          q ^ RNotesQseries.triangular n) := by
      rw [hsign]
      ring
    _ = -((-1 : ℂ) ^ n * a ^ (2 * n + 1) *
          q ^ RNotesQseries.triangular n) := by rw [haPow]

theorem firstSeries_specialization (a q : ℂ) :
    Entry_6_3_1_Fubini.firstSeries a⁻¹ a q = -oddThetaSeries a q := by
  rw [Entry_6_3_1_Fubini.firstSeries, oddThetaSeries, ← tsum_neg]
  exact tsum_congr (firstTerm_specialization a q)

theorem secondTerm_specialization (a q : ℂ) (n : ℕ) :
    Entry_6_3_1_Fubini.secondCorrectedTerm a⁻¹ a q n =
      Entry_6_3_2_Auxiliary.continuedLeftTerm a q n := by
  unfold Entry_6_3_1_Fubini.secondCorrectedTerm
    Entry_6_3_2_Auxiliary.continuedLeftTerm
    Entry_6_3_2_Auxiliary.continuationTail
  simp only [inv_inv]
  have haPow : a ^ n * a ^ n = a ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (-1 : ℂ) ^ n * a ^ n * a ^ n *
          q ^ RNotesQseries.triangular n *
          Entry_6_3_1_Coefficients.shiftedTail a q n =
        (-1 : ℂ) ^ n * (a ^ n * a ^ n) *
          q ^ RNotesQseries.triangular n *
          Entry_6_3_1_Coefficients.shiftedTail a q n := by ring
    _ = _ := by rw [haPow]

theorem secondSeries_specialization (a q : ℂ) :
    Entry_6_3_1_Fubini.secondCorrectedSeries a⁻¹ a q =
      Entry_6_3_2_Auxiliary.continuedLeftSeries a q := by
  rw [Entry_6_3_1_Fubini.secondCorrectedSeries,
    Entry_6_3_2_Auxiliary.continuedLeftSeries]
  exact tsum_congr (secondTerm_specialization a q)

theorem inverseShiftedTail_zero (a q : ℂ) :
    Entry_6_3_1_Coefficients.shiftedTail a⁻¹ q 0 =
      inverseProduct a q := by
  simp [Entry_6_3_1_Coefficients.shiftedTail, inverseProduct]

/-- Entry 6.3.1 under `(old a, old b)=(1/a,a)`, normalized termwise. -/
theorem entry631_specialization (a q : ℂ) (h : printedDomain a q) :
    continuedLeftSeries a q =
      -oddThetaSeries a q +
        (1 + a) * inverseProduct a q *
          Entry_6_3_2_Auxiliary.continuedLeftSeries a q := by
  have h631 := Entry_6_3_1_Fubini.correctedIdentity
    a⁻¹ a q h.1 (inv_ne_zero h.2)
  rw [Entry_6_3_1_Fubini.correctedStatement] at h631
  change continuedLeftSeries a q = _ at h631
  rw [firstSeries_specialization a q,
    secondSeries_specialization a q, inverseShiftedTail_zero] at h631
  simpa using h631

/-- The corrected theorem holds throughout the printed parameter domain. -/
theorem correctedIdentity (a q : ℂ) (h : printedDomain a q) :
    correctedStatement a q := by
  have h631 := entry631_specialization a q h
  have h941 := Entry_6_3_2_Auxiliary.correctedIdentity a q h.1
  rw [Entry_6_3_2_Auxiliary.correctedStatement] at h941
  change Entry_6_3_2_Auxiliary.continuedLeftSeries a q =
    aProduct a q * partialThetaSeries a q at h941
  rw [correctedStatement, h631, h941]
  ring

/-! ## Bridges to the printed quotient display -/

theorem products_mul_literalLeftSeries
    (a q : ℂ) (h : printedDomain a q) (hreg : LiteralAdmissible a q) :
    (aProduct a q * inverseProduct a q) * literalLeftSeries a q =
      continuedLeftSeries a q := by
  have h631reg : Entry_6_3_1.LiteralAdmissible a⁻¹ a q :=
    ⟨hreg.2, hreg.1⟩
  have hbridge := Entry_6_3_1.products_mul_literalLeftSeries
    a⁻¹ a q h.1 h631reg
  unfold Entry_6_3_1.literalLeftSeries at hbridge
  rw [continuedLeftSeries, literalLeftSeries, aProduct, inverseProduct]
  calc
    (qPochhammerInfinity (-a * q) q *
          qPochhammerInfinity (-a⁻¹ * q) q) *
        (∑' n : ℕ, literalLeftTerm a q n) =
      (qPochhammerInfinity (-a⁻¹ * q) q *
          qPochhammerInfinity (-a * q) q) *
        (∑' n : ℕ, Entry_6_3_1.literalLeftTerm a⁻¹ a q n) := by
      congr 1
      · ring
      · apply tsum_congr
        intro n
        unfold literalLeftTerm Entry_6_3_1.literalLeftTerm
        congr 1
        ring
    _ = Entry_6_3_1_Fubini.leftCorrectedSeries a⁻¹ a q := hbridge

theorem literalProducts_ne_zero
    (a q : ℂ) (h : printedDomain a q) (hreg : LiteralAdmissible a q) :
    aProduct a q ≠ 0 ∧ inverseProduct a q ≠ 0 := by
  exact ⟨qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-a * q) q h.1 hreg.1,
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-a⁻¹ * q) q h.1 hreg.2⟩

/-- On the explicit regular locus the corrected theorem is exactly the
identity printed by Andrews and Berndt. -/
theorem regularLocusIdentity (a q : ℂ) (h : printedDomain a q)
    (hreg : LiteralAdmissible a q) : literalStatement a q := by
  obtain ⟨haInf, hiInf⟩ := literalProducts_ne_zero a q h hreg
  have hprod : aProduct a q * inverseProduct a q ≠ 0 :=
    mul_ne_zero haInf hiInf
  have hleft := products_mul_literalLeftSeries a q h hreg
  have hcorrected := correctedIdentity a q h
  rw [correctedStatement] at hcorrected
  rw [literalStatement]
  apply mul_left_cancel₀ hprod
  calc
    (aProduct a q * inverseProduct a q) * literalLeftSeries a q =
        continuedLeftSeries a q := hleft
    _ = (1 + a) * inverseProduct a q * aProduct a q *
          partialThetaSeries a q - oddThetaSeries a q := hcorrected
    _ = (aProduct a q * inverseProduct a q) *
        ((1 + a) * partialThetaSeries a q -
          1 / (aProduct a q * inverseProduct a q) *
            oddThetaSeries a q) := by
      field_simp [hprod, haInf, hiInf]

/-- The two product bridges record precisely how the formal continuation
relates to the source's ordinary quotient display. -/
theorem relationToSource (a q : ℂ) (h : printedDomain a q)
    (hreg : LiteralAdmissible a q) :
    (aProduct a q * inverseProduct a q) * literalLeftSeries a q =
        continuedLeftSeries a q ∧
      aProduct a q * Entry_6_3_2_Auxiliary.literalLeftSeries a q =
        Entry_6_3_2_Auxiliary.continuedLeftSeries a q := by
  exact ⟨products_mul_literalLeftSeries a q h hreg,
    Entry_6_3_2_Auxiliary.clearingProduct_mul_literalLeftSeries
      a q h.1 hreg.1⟩

/-! ## Failure of the printed parameter domain -/

theorem printedDomain_allows_a_pole :
    printedDomain (-2) (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible (-2) (1 / 2 : ℂ) := by
  constructor
  · exact ⟨by norm_num [Complex.norm_real], by norm_num⟩
  · intro hreg
    have hbad := hreg.1 1
    norm_num [Entry_6_3_1.DenominatorAdmissible,
      Upstream.finiteQPoch] at hbad

theorem printedDomain_allows_inverse_pole :
    printedDomain (-(1 / 2)) (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible (-(1 / 2)) (1 / 2 : ℂ) := by
  constructor
  · constructor
    · norm_num [Complex.norm_real]
    · norm_num
  · intro hreg
    have hbad := hreg.2 1
    norm_num [Entry_6_3_1.DenominatorAdmissible,
      Upstream.finiteQPoch] at hbad

theorem printedDomain_has_literal_failures :
    (printedDomain (-2) (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible (-2) (1 / 2 : ℂ)) ∧
      (printedDomain (-(1 / 2)) (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible (-(1 / 2)) (1 / 2 : ℂ)) := by
  exact ⟨printedDomain_allows_a_pole, printedDomain_allows_inverse_pole⟩

end

end RNotes.PartII.Chapter06.Entry_6_3_2


