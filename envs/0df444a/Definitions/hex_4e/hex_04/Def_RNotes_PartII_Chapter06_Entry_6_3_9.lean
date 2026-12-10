-- Prove2me | Definitions.hex_4e.hex_04.Def_RNotes_PartII_Chapter06_Entry_6_3_9
-- name    : RNotes_PartII_Chapter06_Entry_6_3_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:09:06.31414+00:00
-- url     : https://prove2.me/theorems/4e049653-70f1-59be-9167-b0eccc2b742c
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_9
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_9 of the rnote repository at 968ff9e5.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.3.9

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.3.9 is a
displayed identity of source kind `identity`.  The exact source record is
`AB-LN-P2-C06-ENTRY-06.03.09-P01`: notebook page 29, printed pages 122--123,
and one-based full-volume PDF pages 130--131.  The source gives `a ≠ 0` and
uses the standing Chapter 6 disk `‖q‖ < 1`; both sums in the display run over
`n = 0, 1, 2, ...`, and every q-Pochhammer factor has the displayed base
`q^2`.

The literal display is retained below.  Its printed parameter condition does
not itself state nonvanishing of the finite denominator families or of the
two denominator infinite products, so `LiteralAdmissible` records those
ordinary-quotient obligations separately.  This is a source-domain omission,
not a correction of the displayed identity.  The printed proof also uses an
intermediate reciprocal `q` parameter; endpoint coverage and the proof are
not supplied by this statement-layer file.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_9

open RNotes
open scoped BigOperators

noncomputable section

/-- Stable source identifier for the sole candidate part in Entry 6.3.9. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.03.09-P01"

/-- Human-readable notebook, printed-page, and one-based PDF locators for the
source display encoded in this module. -/
def sourceLocator : String :=
  "notebook p. 29; printed pp. 122--123; full-volume PDF pp. 130--131"

/-- The source kind is a displayed infinite-series identity with a proof. -/
def sourceKind : String := "displayed identity"

/-- The source status records the omitted ordinary-quotient regularity and the
fact that this module is only a literal statement layer. -/
def sourceStatus : String :=
  "literal display retained; finite and infinite denominator regularity is omitted by the source; proof not formalized here"

/-! ## Source domain and ordinary quotient obligations -/

/-- The explicit `a ≠ 0` condition and the inherited Chapter 6 open disk. -/
def printedDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ a ≠ 0

/-- Nonvanishing of every finite denominator and of the two displayed
infinite-product denominators in the ordinary reading of Entry 6.3.9. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  (∀ n : ℕ,
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0) ∧
  (∀ n : ℕ,
    Upstream.finiteQPoch (-(q ^ 2 / a)) (q ^ 2) n ≠ 0) ∧
  qPochhammerInfinity (-a * q ^ 2) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (-(q ^ 2 / a)) (q ^ 2) ≠ 0

/-! ## Literal source series -/

/-- The left summand in the source display, with its base-`q^2` denominator
families and the source exponent `2*n`. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n * q ^ (2 * n) /
    (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-(q ^ 2 / a)) (q ^ 2) n)

/-- The unilateral left series in Entry 6.3.9, summed from `n = 0`. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The first right-hand summand, retaining the source's ordinary power
`(-a)^n` and triangular exponent `n*(n+1)/2`. -/
noncomputable def thetaTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-a) ^ n * q ^ (n * (n + 1) / 2)

/-- The first right-hand series in Entry 6.3.9. -/
noncomputable def thetaSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, thetaTerm a q n

/-- The cubic correction summand with exponent `3*n^2 + 2*n` and the
source factor `1 - a*q^(2*n+1)`. -/
noncomputable def cubicTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n) * q ^ (3 * n ^ 2 + 2 * n) *
    (1 - a * q ^ (2 * n + 1))

/-- The cubic correction series in the second right-hand term. -/
noncomputable def cubicSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, cubicTerm a q n

/-- The literal quotient identity displayed as Entry 6.3.9.  Its ordinary
analytic reading uses `printedDomain` together with `LiteralAdmissible`; the
definition itself preserves the source formula without silently changing its
domain. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    (1 + a) * thetaSeries a q -
      (a * qPochhammerInfinity q (q ^ 2) /
        (qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-(q ^ 2 / a)) (q ^ 2))) *
        cubicSeries a q

end

end RNotes.PartII.Chapter06.Entry_6_3_9


