-- Prove2me | Definitions.hex_bb.hex_df.Def_RNotes_PartI_Chapter16_Entry_16_1_2
-- name    : RNotes_PartI_Chapter16_Entry_16_1_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:40:38.900787+00:00
-- url     : https://prove2.me/theorems/bbdf3696-a562-5257-a153-72e6075c9eef
-- title:
--   Lost Notebook formalization support module PartI.Chapter16.Entry_16_1_2
-- statement:
--   Support module `RNotes.PartI.Chapter16.Entry_16_1_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter16.Entry_16_1_2 of the rnote repository at 70aab5fc.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.2

Source: Andrews--Berndt, printed page 367, one-based PDF page 370,
equation (16.1.4). Candidate source item:
`AB-LN-P1-C16-ENTRY-16.01.02-P01`.
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_2

open MeasureTheory RNotes

/-- `AB-LN-P1-C16-ENTRY-16.01.02-P01`: equation (16.1.4), retaining the
source's Gaussian nome rather than treating the base as independent. -/
noncomputable def literalStatement (a : ℂ) (m k : ℝ) : Prop :=
  ‖a‖ < 1 →
    (∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
      qPochhammerInfinity
        (-a * Complex.exp (-(k : ℂ) ^ 2 + 2 * k * x))
        (Complex.exp (-2 * (k : ℂ) ^ 2))) =
    Real.sqrt Real.pi * Complex.exp (m ^ 2) /
      qPochhammerInfinity (a * Complex.exp (2 * m * k))
        (Complex.exp (-2 * (k : ℂ) ^ 2))

end RNotes.PartI.Chapter16.Entry_16_1_2


