-- Prove2me | Definitions.hex_42.hex_73.Def_RNotes_PartII_Chapter06_Entry_6_3_15
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:09:17.766263+00:00
-- url     : https://prove2.me/theorems/4273433d-134c-52bc-96a6-1fa7f9dbec0f
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15 of the rnote repository at 968ff9e5.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.3.15

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.3.15,
notebook page 29, printed pages 127--128, and one-based full-volume PDF
pages 135--136, records the identity with source ID
`AB-LN-P2-C06-ENTRY-06.03.15-P01`.

Source kind: printed-book q-series identity.  The variable is complex `q`,
and every displayed sum runs over `n >= 0`.  The entry itself says only "We
have" and gives no additional local condition; the ambient Chapter 6
q-series convention is `|q| < 1`, represented here by `chapterDomain`.  The
source status is `SOURCE-UNDERSPECIFIED` for the proof's complex-domain
coverage: the authors explicitly assume that `q` is real while taking real
parts in (6.3.19)--(6.3.20).  Extending that proof chart to the source
statement's ambient complex parameter is an omission/blocker, not a silently
added hypothesis.  This file only defines the source-facing expression and
makes no proof or convergence claim.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_15

open RNotes
open scoped BigOperators

noncomputable section

/-- Stable source identity for the single candidate part of Entry 6.3.15. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.03.15-P01"

/-- The ambient open unit-disk condition for the base of the q-series. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The source entry has no local condition beyond the Chapter 6 base
convention. -/
def printedDomain (q : ℂ) : Prop :=
  chapterDomain q

/-- The left summand in Entry 6.3.15. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q q (2 * n) * q ^ (2 * n) /
    Upstream.finiteQPoch (q ^ 6) (q ^ 6) n

/-- The first partial-theta summand on the right-hand side. -/
noncomputable def firstRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (18 * n ^ 2 + 3 * n) *
    (1 - q ^ (12 * n + 3) + q ^ (18 * n + 6) -
      q ^ (30 * n + 15))

/-- The second partial-theta summand on the right-hand side. -/
noncomputable def secondRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) *
    (1 + q ^ (2 * n + 1))

/-- The left series in Entry 6.3.15. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The first series on the right-hand side. -/
noncomputable def firstRightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm q n

/-- The second series on the right-hand side. -/
noncomputable def secondRightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, secondRightTerm q n

/-- The product quotient multiplying the second right-hand series. -/
noncomputable def rightProductFactor (q : ℂ) : ℂ :=
  qPochhammerInfinity q q /
    qPochhammerInfinity (q ^ 6) (q ^ 6)

/-- Entry 6.3.15 in the source's displayed normalization. -/
def literalStatement (q : ℂ) : Prop :=
  leftSeries q =
    (3 / 2 : ℂ) * firstRightSeries q -
      (1 / 2 : ℂ) * rightProductFactor q * secondRightSeries q

end

end RNotes.PartII.Chapter06.Entry_6_3_15


