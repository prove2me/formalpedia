-- Prove2me | Definitions.hex_c9.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_6_1
-- name    : RNotes_PartII_Chapter06_Entry_6_6_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:09:12.423481+00:00
-- url     : https://prove2.me/theorems/c96acc4f-5d0c-5663-908c-496130b47727
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_6_1
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_6_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_6_1 of the rnote repository at 968ff9e5.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.6.1

Source metadata for this candidate:

* source ID: `AB-LN-P2-C06-ENTRY-06.06.01-P01`;
* notebook locator: page 12;
* printed locator: page 147;
* one-based full-volume PDF locator: page 155;
* source kind: the Entry identity displayed on PDF page 155 (not the earlier
  discussion of Theorem 6.6.1 on PDF page 149);
* literal variables and ranges: `a` is a nonzero complex number, `q` is the
  inherited Chapter 6 base, and every displayed sum has index
  `n = 0, 1, 2, ...`; the source writes `(x)_n` and `(x)_∞` with the
  chapter's suppressed base `q`;
* ambiguity status: the suppressed q-Pochhammer base is fixed by the chapter
  convention, while `a ≠ 0` is the only parameter restriction printed in
  the Entry display;
* correction status: no correction or proof is asserted in this statement
  layer;
* omission status: the Entry line does not state finite- or infinite-product
  nonvanishing hypotheses (nor convergence hypotheses).  `LiteralAdmissible`
  records the ordinary denominator locus separately, and no earlier theorem
  discussion is imported as an additional source claim.

The source-facing declarations below preserve the PDF155 Entry display only.
They are literal syntax and do not complete its printed proof or assign
ordinary quotient semantics at omitted singular parameters.
-/

namespace RNotes.PartII.Chapter06.Entry_6_6_1

open RNotes
open scoped BigOperators

noncomputable section

/-- Stable source identifier for the PDF155 Entry 6.6.1 display. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.06.01-P01"

/-- The inherited Chapter 6 analytic condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The parameter condition printed in the PDF155 Entry display. -/
def printedDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ a ≠ 0

/-- Nonvanishing of every finite prefix of a q-Pochhammer product. -/
def DenominatorAdmissible (x q : ℂ) : Prop :=
  ∀ n : ℕ, Upstream.finiteQPoch x q n ≠ 0

/-- The ordinary finite and infinite denominator locus of the PDF155
display.  The two families are `(-a*q;q)` and `(-q/a;q)`. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  DenominatorAdmissible (-a * q) q ∧
    DenominatorAdmissible (-(q / a)) q ∧
    qPochhammerInfinity (-a * q) q ≠ 0 ∧
    qPochhammerInfinity (-(q / a)) q ≠ 0

/-- The left summand in the PDF155 Entry 6.6.1 display.  The source's
`(q^(n+1))_n`, `(-a*q)_n`, and `(-q/a)_n` all use base `q`. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ (n + 1)) q n * q ^ n /
    (Upstream.finiteQPoch (-a * q) q n *
      Upstream.finiteQPoch (-(q / a)) q n)

/-- The left series in the PDF155 Entry display, summed over `n ≥ 0`. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The summand of the first series on the right of the PDF155 display. -/
noncomputable def firstRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))

/-- The first right-hand series in Entry 6.6.1. -/
noncomputable def firstRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm a q n

/-- The summand of the final series on the right of the PDF155 display. -/
noncomputable def secondRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (3 * n) * q ^ (3 * n ^ 2 + 2 * n) *
    (1 + a * q ^ (2 * n + 1))

/-- The final right-hand series in Entry 6.6.1. -/
noncomputable def secondRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondRightTerm a q n

/-- The outside quotient multiplying the final series in the source display. -/
noncomputable def rightProductRatio (a q : ℂ) : ℂ :=
  a /
    (qPochhammerInfinity (-a * q) q *
      qPochhammerInfinity (-(q / a)) q)

/-- Entry 6.6.1 exactly as displayed on PDF page 155. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    (1 + a) * firstRightSeries a q -
      rightProductRatio a q * secondRightSeries a q

end

end RNotes.PartII.Chapter06.Entry_6_6_1


