-- Prove2me | Definitions.hex_e8.hex_bf.Def_RNotes_PartI_Chapter16_Entry_16_1_4
-- name    : RNotes_PartI_Chapter16_Entry_16_1_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:00:32.831382+00:00
-- url     : https://prove2.me/theorems/e8bfead1-7683-5074-8881-7485344b6b23
-- title:
--   Lost Notebook formalization support module PartI.Chapter16.Entry_16_1_4
-- statement:
--   Support module `RNotes.PartI.Chapter16.Entry_16_1_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter16.Entry_16_1_4 of the rnote repository at 70aab5fc.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.4

Source: Andrews--Berndt, printed page 368, one-based PDF page 371,
equation (16.1.6). Candidate source item:
`AB-LN-P1-C16-ENTRY-16.01.04-P01`.
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_4

open MeasureTheory RNotes

/-- `AB-LN-P1-C16-ENTRY-16.01.04-P01`: Askey's two-product Gaussian
integral, equation (16.1.6). -/
noncomputable def literalStatement (a b : ℂ) (m k : ℝ) : Prop :=
  ‖a‖ < 1 ∧ ‖b‖ < 1 →
    (∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
      qPochhammerInfinity
        (-a * Complex.exp (-2 * (k : ℂ) ^ 2 + 2 * k * x))
        (Complex.exp (-2 * (k : ℂ) ^ 2)) *
      qPochhammerInfinity
        (-b * Complex.exp (-2 * (k : ℂ) ^ 2 - 2 * k * x))
        (Complex.exp (-2 * (k : ℂ) ^ 2))) =
    Real.sqrt Real.pi * Complex.exp (m ^ 2) *
      qPochhammerInfinity (a * b * Complex.exp (-2 * (k : ℂ) ^ 2))
        (Complex.exp (-2 * (k : ℂ) ^ 2)) /
      (qPochhammerInfinity
          (a * Complex.exp (-(k : ℂ) ^ 2 + 2 * m * k))
          (Complex.exp (-2 * (k : ℂ) ^ 2)) *
        qPochhammerInfinity
          (b * Complex.exp (-(k : ℂ) ^ 2 - 2 * m * k))
          (Complex.exp (-2 * (k : ℂ) ^ 2)))

end RNotes.PartI.Chapter16.Entry_16_1_4


