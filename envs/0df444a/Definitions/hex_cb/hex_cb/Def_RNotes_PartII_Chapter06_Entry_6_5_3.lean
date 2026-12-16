-- Prove2me | Definitions.hex_cb.hex_cb.Def_RNotes_PartII_Chapter06_Entry_6_5_3
-- name    : RNotes_PartII_Chapter06_Entry_6_5_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:46:13.220085+00:00
-- url     : https://prove2.me/theorems/cbcb9ba4-6924-588f-9857-413085366a0d
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_3
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_3 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.5.3

Source metadata for this candidate:

* source ID: `AB-LN-P2-C06-ENTRY-06.05.03-P01`;
* notebook locator: page 21;
* printed locator: pages 140--141;
* one-based full-volume PDF locator: pages 148--149;
* source kind: an Andrews--Berndt Entry identity, with its printed proof
  continuing from PDF page 148 to PDF page 149;
* literal variables and ranges: `a` is an arbitrary complex number, `q` is
  the inherited Chapter 6 base, and every displayed sum has index
  `n = 0, 1, 2, ...`; the source writes `(x)_n` and `(x)_∞` with the
  chapter's suppressed base `q`, while the `q²` bases are displayed;
* ambiguity status: the q-Pochhammer bases are fixed by that chapter
  convention, but quotient expressions are not ordinary expressions when a
  displayed denominator vanishes;
* correction status: no correction or proof is asserted in this statement
  layer;
* omission status: the Entry line does not state finite- or infinite-product
  nonvanishing hypotheses (nor convergence hypotheses).  `LiteralAdmissible`
  records the ordinary denominator locus separately; it is not inserted into
  `literalStatement` as a fabricated source hypothesis.

The source line says only “For any complex number `a`”; `printedDomain`
records the inherited analytic convention `‖q‖ < 1` and leaves `a`
unrestricted.  The declarations below are source-facing literal syntax only.
They do not complete the printed proof or assign ordinary quotient semantics
at omitted singular parameters.
-/

namespace RNotes.PartII.Chapter06.Entry_6_5_3

open RNotes
open scoped BigOperators

noncomputable section

/-- Stable source identifier for the displayed Entry 6.5.3 candidate. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.05.03-P01"

/-- The inherited Chapter 6 analytic condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Entry 6.5.3 leaves `a` unrestricted and inherits the chapter base disk. -/
def printedDomain (_a q : ℂ) : Prop :=
  chapterDomain q

/-- Nonvanishing of every finite prefix of a q-Pochhammer product. -/
def DenominatorAdmissible (x q : ℂ) : Prop :=
  ∀ n : ℕ, Upstream.finiteQPoch x q n ≠ 0

/-- The ordinary finite and infinite denominator locus of the displayed
identity.  The first conjunct covers `(-q;q)_n`; the second covers
`(a*q;q²)_n`; the final conjunct covers the displayed outside denominator. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  DenominatorAdmissible (-q) q ∧
    DenominatorAdmissible (a * q) (q ^ 2) ∧
    qPochhammerInfinity (a * q) (q ^ 2) ≠ 0

/-- The left summand of Entry 6.5.3, with the source's suppressed base `q`.
The second q-Pochhammer has the explicitly displayed base `q²`. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  q ^ n /
    (Upstream.finiteQPoch (-q) q n *
      Upstream.finiteQPoch (a * q) (q ^ 2) n)

/-- The left series in the Entry 6.5.3 display, summed over `n ≥ 0`. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The first series on the right of Entry 6.5.3. -/
noncomputable def firstRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (2 * n ^ 2) /
    Upstream.finiteQPoch (a * q) (q ^ 2) n

/-- The first right-hand series in the Entry 6.5.3 display. -/
noncomputable def firstRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm a q n

/-- The summand in the final series of Entry 6.5.3. -/
noncomputable def secondRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      Upstream.finiteQPoch q (q ^ 2) n * a ^ n * q ^ (n ^ 2)

/-- The final right-hand series in the Entry 6.5.3 display. -/
noncomputable def secondRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondRightTerm a q n

/-- The outside quotient multiplying the final series in the source display. -/
noncomputable def rightProductRatio (a q : ℂ) : ℂ :=
  qPochhammerInfinity q (q ^ 2) /
    qPochhammerInfinity (a * q) (q ^ 2)

/-- Entry 6.5.3 exactly in source-facing literal series notation. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    2 * firstRightSeries a q -
      rightProductRatio a q * secondRightSeries a q

end

end RNotes.PartII.Chapter06.Entry_6_5_3


