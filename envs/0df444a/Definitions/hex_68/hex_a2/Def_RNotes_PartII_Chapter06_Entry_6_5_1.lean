-- Prove2me | Definitions.hex_68.hex_a2.Def_RNotes_PartII_Chapter06_Entry_6_5_1
-- name    : RNotes_PartII_Chapter06_Entry_6_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:45:20.6071+00:00
-- url     : https://prove2.me/theorems/68a21fd6-70b2-5d5d-a150-262c51f991ce
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_1
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_1 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.5.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.5.1,
notebook page 31, printed pages 134--136, and one-based full-volume PDF pages
142--144.  The source kind is a paired statement: formulas (6.5.2) and
(6.5.3) are presented together, and the source says their proofs are
intertwined.  The source identifier is
`AB-LN-P2-C06-ENTRY-06.05.01-P01`.

The two formulas are recorded as separate literal propositions, each with its
own term declarations and its own formula locator.  Both use `n = 0,1,2,...`
and the chapter disk `‖q‖ < 1`; no parameter other than `q` occurs in the
display.  The statement transcription is `SOURCE-VERIFIED` at the
statement layer, with no ambiguity, correction, or source omission observed
on the inspected pages.  The first proof temporarily assumes real `q`; that
proof-local condition is not silently added to either printed statement.
This file contains no proof claim.
-/

namespace RNotes.PartII.Chapter06.Entry_6_5_1

open RNotes
open scoped BigOperators

noncomputable section

/-- The stable source identifier for the candidate at notebook p. 31, printed
pp. 134--136 (one-based full-volume PDF pp. 142--144).  The source kind is a
paired statement; its status is `SOURCE-VERIFIED`, with no ambiguity,
correction, or source omission recorded. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.05.01-P01"

/-- The chapter condition `‖q‖ < 1`; both displayed formulas use only the
complex variable `q`, with `n = 0,1,2,...`. -/
def printedDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand of formula (6.5.2), source ID
`AB-LN-P2-C06-ENTRY-06.05.01-P01`, notebook p. 31, printed p. 134, PDF
p. 142, with denominator `(-q;q)_(2n)`. -/
noncomputable def firstLeftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / Upstream.finiteQPoch (-q) q (2 * n)

/-- The first right-hand summand of formula (6.5.2), source ID
`AB-LN-P2-C06-ENTRY-06.05.01-P01`, notebook p. 31, printed p. 134, PDF
p. 142. -/
noncomputable def firstRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (12 * n ^ 2 + n) * (1 - q ^ (22 * n + 11))

/-- The second right-hand summand of formula (6.5.2), source ID
`AB-LN-P2-C06-ENTRY-06.05.01-P01`, notebook p. 31, printed p. 134, PDF
p. 142, including its outside factor `q` in the enclosing statement. -/
noncomputable def secondRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (12 * n ^ 2 + 7 * n) * (1 - q ^ (10 * n + 5))

/-- Formula (6.5.2), source ID `AB-LN-P2-C06-ENTRY-06.05.01-P01`, notebook
p. 31, displayed on printed p. 134 (PDF p. 142); its proof continues on
printed pp. 135--136 (PDF pp. 143--144). -/
noncomputable def part01LiteralStatement (q : ℂ) : Prop :=
  (∑' n : ℕ, firstLeftTerm q n) =
    (∑' n : ℕ, firstRightTerm q n) +
      q * (∑' n : ℕ, secondRightTerm q n)

/-- The left summand of formula (6.5.3), source ID
`AB-LN-P2-C06-ENTRY-06.05.01-P01`, notebook p. 31, printed p. 134, PDF
p. 142, with denominator `(-q;q)_(2n+1)`. -/
noncomputable def secondLeftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / Upstream.finiteQPoch (-q) q (2 * n + 1)

/-- The first right-hand summand of formula (6.5.3), source ID
`AB-LN-P2-C06-ENTRY-06.05.01-P01`, notebook p. 31, printed p. 134, PDF
p. 142. -/
noncomputable def thirdRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (12 * n ^ 2 + 5 * n) * (1 - q ^ (14 * n + 7))

/-- The second right-hand summand of formula (6.5.3), source ID
`AB-LN-P2-C06-ENTRY-06.05.01-P01`, notebook p. 31, printed p. 134, PDF
p. 142, including its outside factor `q^2` in the enclosing statement. -/
noncomputable def fourthRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (12 * n ^ 2 + 11 * n) * (1 - q ^ (2 * n + 1))

/-- Formula (6.5.3), source ID `AB-LN-P2-C06-ENTRY-06.05.01-P01`, notebook
p. 31, displayed on printed p. 134 (PDF p. 142); its proof continues on
printed pp. 135--136 (PDF pp. 143--144). -/
noncomputable def part02LiteralStatement (q : ℂ) : Prop :=
  (∑' n : ℕ, secondLeftTerm q n) =
    (∑' n : ℕ, thirdRightTerm q n) +
      q ^ 2 * (∑' n : ℕ, fourthRightTerm q n)

end

end RNotes.PartII.Chapter06.Entry_6_5_1


