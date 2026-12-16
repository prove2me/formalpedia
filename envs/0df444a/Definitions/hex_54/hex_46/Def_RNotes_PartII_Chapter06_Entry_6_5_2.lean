-- Prove2me | Definitions.hex_54.hex_46.Def_RNotes_PartII_Chapter06_Entry_6_5_2
-- name    : RNotes_PartII_Chapter06_Entry_6_5_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:46:26.909166+00:00
-- url     : https://prove2.me/theorems/5446105b-1644-5b8b-a9f2-33e7700a7761
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_2
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_2 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.5.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.5.2,
notebook page 31, printed pages 137--139, and one-based full-volume PDF pages
145--147.  The source kind is one entry containing four linked displayed
identities: (6.5.7), (6.5.8), (6.5.9), and (6.5.10).  The source explicitly
says that the four identities are included together because their proofs are
intertwined.  The source identifier is
`AB-LN-P2-C06-ENTRY-06.05.02-P01`.

Each formula is represented by a separate declaration.  Every unilateral or
bilateral sum keeps its source index set (`n : ℕ` or `n : ℤ`) and its exact
exponent; no equality between the four formulas is inferred in this
statement-only file.  The chapter disk `‖q‖ < 1` is recorded, with no extra
parameter restriction printed.  The transcription is
`SOURCE-VERIFIED` at the statement layer: the finite `(q;q)_k` factors and
the displayed `phi(-q)`/`(q;q)_∞` denominators are nonzero on this disk by
the existing open-disk product and theta lemmas.  This file contains no proof
claim.
-/

namespace RNotes.PartII.Chapter06.Entry_6_5_2

open RNotes
open scoped BigOperators

noncomputable section

/-- The stable source identifier for the candidate at notebook p. 31, printed
pp. 137--139 (one-based full-volume PDF pp. 145--147).  The source kind is
one entry with four linked displayed identities; its status is
`SOURCE-VERIFIED` because the printed disk implies ordinary quotient
regularity for every displayed denominator. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.05.02-P01"

/-- The chapter condition `‖q‖ < 1`; unilateral indices are `n : ℕ` and
bilateral indices are `n : ℤ`, exactly as separated below. -/
def printedDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand of (6.5.7), source ID
`AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook p. 31, printed p. 137, PDF
p. 145, with the source denominator `(q)_(2n)`. -/
noncomputable def firstLeftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / Upstream.finiteQPoch q q (2 * n)

/-- The first bilateral summand in (6.5.7), source ID
`AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook p. 31, printed p. 137, PDF
p. 145.  The integer exponent is written with `zpow` notation so the
source's bilateral index is retained literally. -/
noncomputable def firstThetaTerm (q : ℂ) (n : ℤ) : ℂ :=
  q ^ (12 * n ^ 2 + n)

/-- The second bilateral summand in the bracket of (6.5.7), source ID
`AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook p. 31, printed p. 137, PDF
p. 145. -/
noncomputable def secondThetaTerm (q : ℂ) (n : ℤ) : ℂ :=
  q ^ (12 * n ^ 2 + 7 * n)

/-- The function `ϕ(-q)` recalled by the source from (1.4.9), represented
by the direct bilateral theta series; source ID
`AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook p. 31, printed p. 137, PDF
p. 145. -/
noncomputable def phiNeg (q : ℂ) : ℂ :=
  ramanujanTheta (-q) (-q)

/-- Ordinary regularity obligations for every denominator appearing in the
four linked displays.  They are retained as an explicit interface, although
the printed disk condition implies them by the existing nonvanishing lemmas. -/
def LiteralAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch q q (2 * n) ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch q q (2 * n + 1) ≠ 0) ∧
  phiNeg q ≠ 0 ∧
  qPochhammerInfinity q q ≠ 0

/-- Formula (6.5.7), source ID `AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook
p. 31, displayed on printed p. 137 (PDF p. 145); the entry's proof continues
through printed pp. 138--139 (PDF pp. 146--147).  The two bilateral
numerator lanes remain separate. -/
noncomputable def part01LiteralStatement (q : ℂ) : Prop :=
  (∑' n : ℕ, firstLeftTerm q n) =
    1 / phiNeg q *
      ((∑' n : ℤ, firstThetaTerm q n) -
        q * (∑' n : ℤ, secondThetaTerm q n))

/-- Formula (6.5.8), source ID `AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook
p. 31, printed p. 137 (PDF p. 145).  The source's `f(q^5,q^3)` is
represented by the direct two-parameter theta function `ramanujanTheta`. -/
noncomputable def part02LiteralStatement (q : ℂ) : Prop :=
  (∑' n : ℕ, firstLeftTerm q n) =
    ramanujanTheta (q ^ 5) (q ^ 3) /
      qPochhammerInfinity q q

/-- The left summand of (6.5.9), source ID
`AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook p. 31, printed p. 137, PDF
p. 145, with denominator `(q)_(2n+1)`. -/
noncomputable def secondLeftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / Upstream.finiteQPoch q q (2 * n + 1)

/-- The first bilateral summand in the bracket of (6.5.9), source ID
`AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook p. 31, printed p. 137, PDF
p. 145. -/
noncomputable def thirdThetaTerm (q : ℂ) (n : ℤ) : ℂ :=
  q ^ (12 * n ^ 2 + 5 * n)

/-- The second bilateral summand in the bracket of (6.5.9), source ID
`AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook p. 31, printed p. 137, PDF
p. 145. -/
noncomputable def fourthThetaTerm (q : ℂ) (n : ℤ) : ℂ :=
  q ^ (12 * n ^ 2 + 11 * n)

/-- Formula (6.5.9), source ID `AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook
p. 31, displayed on printed p. 137 (PDF p. 145), with the two bilateral
lanes kept independent; its proof continues on printed pp. 138--139 (PDF pp.
146--147). -/
noncomputable def part03LiteralStatement (q : ℂ) : Prop :=
  (∑' n : ℕ, secondLeftTerm q n) =
    1 / phiNeg q *
      ((∑' n : ℤ, thirdThetaTerm q n) -
        q ^ 2 * (∑' n : ℤ, fourthThetaTerm q n))

/-- Formula (6.5.10), source ID `AB-LN-P2-C06-ENTRY-06.05.02-P01`, notebook
p. 31, printed p. 137 (PDF p. 145).  The source's `f(q^7,q)` is represented
by the direct theta function, while `f(-q)` is the Euler product `(q;q)_∞`.
-/
noncomputable def part04LiteralStatement (q : ℂ) : Prop :=
  (∑' n : ℕ, secondLeftTerm q n) =
    ramanujanTheta (q ^ 7) q / qPochhammerInfinity q q

end

end RNotes.PartII.Chapter06.Entry_6_5_2


