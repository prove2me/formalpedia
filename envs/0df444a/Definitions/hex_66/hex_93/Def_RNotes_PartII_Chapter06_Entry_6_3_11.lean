-- Prove2me | Definitions.hex_66.hex_93.Def_RNotes_PartII_Chapter06_Entry_6_3_11
-- name    : RNotes_PartII_Chapter06_Entry_6_3_11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:09:02.934361+00:00
-- url     : https://prove2.me/theorems/66938611-8d9f-5f20-944e-4d270e47fcc5
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_11
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_11` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_11 of the rnote repository at 968ff9e5.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.3.11

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.3.11 is a
displayed identity of source kind `identity`.  The exact source record is
`AB-LN-P2-C06-ENTRY-06.03.11-P01`: notebook page 4, printed pages 124--125,
and one-based full-volume PDF pages 132--133.  The source gives `a ≠ 0`; the
display and its proof use the standing Chapter 6 disk `‖q‖ < 1`.  Each sum
runs over `n = 0, 1, 2, ...`, with the left finite products based at `q` and
`q^2` exactly as displayed.

The literal display is retained below.  The source condition does not state
nonvanishing of its two finite denominator families or of the two denominator
infinite products, so `LiteralAdmissible` records the ordinary-quotient
obligations separately.  This is an omitted regularity condition, not a
correction of the displayed identity.  The printed proof also introduces
`q⁻¹` in its temporary Theorem 6.2.1 parameters, so its route does not by
itself cover the included endpoint `q = 0`. The separate proof module now
checks that endpoint directly and proves the full-domain continued identity
by a finite certificate route; it does not certify the bypassed printed
transformation steps.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_11

open RNotes
open scoped BigOperators

noncomputable section

/-- Stable source identifier for the sole candidate part in Entry 6.3.11. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.03.11-P01"

/-- Human-readable notebook, printed-page, and one-based PDF locators for the
source display encoded in this module. -/
def sourceLocator : String :=
  "notebook p. 4; printed pp. 124--125; full-volume PDF pp. 132--133"

/-- The source kind is a displayed infinite-series identity with a proof. -/
def sourceKind : String := "displayed identity"

/-- The source status records omitted denominator regularity and the proof-only
reciprocal-`q` endpoint issue. -/
def sourceStatus : String :=
  "literal display retained; finite and infinite denominator regularity is omitted by the source; full-domain identity including q=0 proved in Entry_6_3_11_Proof"

/-! ## Source domain and ordinary quotient obligations -/

/-- The explicit `a ≠ 0` condition and the inherited Chapter 6 open disk. -/
def printedDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ a ≠ 0

/-- Nonvanishing of all finite and infinite denominator products in the
ordinary reading of Entry 6.3.11. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  (∀ n : ℕ,
    Upstream.finiteQPoch (-a * q) q n ≠ 0) ∧
  (∀ n : ℕ,
    Upstream.finiteQPoch (-(q / a)) q n ≠ 0) ∧
  qPochhammerInfinity (-a * q) q ≠ 0 ∧
  qPochhammerInfinity (-(q / a)) q ≠ 0

/-! ## Literal source series -/

/-- The left summand in the source display. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n * q ^ n /
    (Upstream.finiteQPoch (-a * q) q n *
      Upstream.finiteQPoch (-(q / a)) q n)

/-- The left series in Entry 6.3.11. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The first right-hand partial-theta summand. -/
noncomputable def thetaTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-a) ^ n * q ^ (n * (n + 1) / 2)

/-- The first right-hand series in Entry 6.3.11. -/
noncomputable def thetaSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, thetaTerm a q n

/-- The second right-hand summand, retaining the source sign, even power of
`a`, and exponent `n*(n+1)`. -/
noncomputable def quadraticTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1))

/-- The second right-hand series in Entry 6.3.11. -/
noncomputable def quadraticSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, quadraticTerm a q n

/-- The source's product coefficient multiplying the second right-hand
series.  Its denominator uses base `q`, whereas its numerator uses base
`q^2`, exactly as in the printed display. -/
noncomputable def correctionFactor (a q : ℂ) : ℂ :=
  a * qPochhammerInfinity q (q ^ 2) /
    (qPochhammerInfinity (-a * q) q *
      qPochhammerInfinity (-(q / a)) q)

/-- The literal identity displayed as Entry 6.3.11. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    (1 + a) * thetaSeries a q -
      correctionFactor a q * quadraticSeries a q

end

end RNotes.PartII.Chapter06.Entry_6_3_11


