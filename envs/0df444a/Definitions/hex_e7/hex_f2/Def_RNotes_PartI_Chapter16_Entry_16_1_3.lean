-- Prove2me | Definitions.hex_e7.hex_f2.Def_RNotes_PartI_Chapter16_Entry_16_1_3
-- name    : RNotes_PartI_Chapter16_Entry_16_1_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:40:39.277481+00:00
-- url     : https://prove2.me/theorems/e7f25999-470f-5290-8cf9-e70489316d7e
-- title:
--   Lost Notebook formalization support module PartI.Chapter16.Entry_16_1_3
-- statement:
--   Support module `RNotes.PartI.Chapter16.Entry_16_1_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter16.Entry_16_1_3 of the rnote repository at 70aab5fc.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.3

Source: Andrews--Berndt, printed page 368, one-based PDF page 371,
equation (16.1.5). Candidate source item:
`AB-LN-P1-C16-ENTRY-16.01.03-P01`.
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_3

open MeasureTheory RNotes

/-- `AB-LN-P1-C16-ENTRY-16.01.03-P01`: the reciprocal-product Gaussian
integral in equation (16.1.5).

CORRECTED 2026-09-19 (master). The right-hand side previously DIVIDED by the
q-Pochhammer factor. The printed (16.1.5), read off page 371 of Book_1.pdf,
MULTIPLIES by it:

  ∫ e^{-x²+2mx} dx / (a e^{2ikx}; e^{-2k²})_∞
      = √π e^{m²} (-a e^{-k²+2imk}; e^{-2k²})_∞ .

Verified numerically against the corrected form at (a,m,k) =
(0.3,0.5,0.4), (0.2,0,0.6), (0.5,-0.3,0.5), (0.7,0.2,0.3): agreement to
3e-10 or better, which is the quadrature floor. The old divided form was off
by 4.4, 0.93, 3.9 and 52 respectively. The `-a` sign was always correct; only
the reciprocal was wrong.

NOTE: The source silently assumes k ≠ 0 so that the nome r = exp(-2k²) satisfies
‖r‖ < 1. At k = 0, the q-product (a;1)_∞ is not convergent, and the identity
fails (verified numerically: LHS ≠ RHS at k=0). -/
noncomputable def literalStatement (a : ℂ) (m k : ℝ) : Prop :=
  k ≠ 0 → ‖a‖ < 1 →
    (∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) /
      qPochhammerInfinity (a * Complex.exp (2 * Complex.I * k * x))
        (Complex.exp (-2 * (k : ℂ) ^ 2))) =
    Real.sqrt Real.pi * Complex.exp (m ^ 2) *
      qPochhammerInfinity
        (-a * Complex.exp (-(k : ℂ) ^ 2 + 2 * Complex.I * m * k))
        (Complex.exp (-2 * (k : ℂ) ^ 2))

end RNotes.PartI.Chapter16.Entry_16_1_3


