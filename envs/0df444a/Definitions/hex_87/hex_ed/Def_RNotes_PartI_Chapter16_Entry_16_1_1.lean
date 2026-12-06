-- Prove2me | Definitions.hex_87.hex_ed.Def_RNotes_PartI_Chapter16_Entry_16_1_1
-- name    : RNotes_PartI_Chapter16_Entry_16_1_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:40:38.071367+00:00
-- url     : https://prove2.me/theorems/87ed7b40-f9dd-5ff3-a090-3c3a622bbae6
-- title:
--   Lost Notebook formalization support module PartI.Chapter16.Entry_16_1_1
-- statement:
--   Support module `RNotes.PartI.Chapter16.Entry_16_1_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter16.Entry_16_1_1 of the rnote repository at 70aab5fc.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.1

Source: Andrews--Berndt, printed page 367, one-based PDF page 370,
equation (16.1.3). Candidate source item:
`AB-LN-P1-C16-ENTRY-16.01.01-P01`.
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_1

open MeasureTheory RNotes
open scoped BigOperators

/-- The source's Gaussian nome convention together with its bound on `a`. -/
def printedDomain (a : ℂ) (k : ℝ) (q : ℂ) : Prop :=
  ‖a‖ < 1 ∧ q = Complex.exp (-2 * (k : ℂ) ^ 2)

/-- The finite denominator `(q;q)_n` in the source summand. -/
def finiteQFactorial (q : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

/-- `AB-LN-P1-C16-ENTRY-16.01.01-P01`: Ramanujan's first Gaussian integral
of an infinite q-product, transcribed as equation (16.1.3). -/
noncomputable def literalStatement (a q : ℂ) (m k : ℝ) : Prop :=
  printedDomain a k q →
    (∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
      qPochhammerInfinity (-a * q * Complex.exp (2 * k * x)) q) =
    Real.sqrt Real.pi *
      ∑' n : ℕ, Complex.exp ((m + n * k : ℝ) ^ 2) * a ^ n *
        q ^ (n * (n + 1) / 2) / finiteQFactorial q n

end RNotes.PartI.Chapter16.Entry_16_1_1


