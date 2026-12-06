-- Prove2me | Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
-- name    : RNotes_PartI_Chapter18_Statements
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:39:43.861617+00:00
-- url     : https://prove2.me/theorems/8aaac17a-65f8-57ca-b07a-806911f27d19
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Statements
-- statement:
--   Support module `RNotes.PartI.Chapter18.Statements` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 36 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Statements of the rnote repository at 10f18208.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 18: Lambert-series statements

Source: Andrews--Berndt, printed pages 396--407, one-based PDF pages
397--408, Entries 18.2.1--18.2.25. Each declaration below corresponds to
one candidate part and preserves the source's displayed indexing.
-/

namespace RNotes.PartI.Chapter18

open RNotes
open scoped BigOperators

def printedDomain (q : ℂ) : Prop := ‖q‖ < 1

noncomputable def phi (q : ℂ) : ℂ := ∑' n : ℤ, q ^ (n ^ 2)
noncomputable def psi (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2)
noncomputable def fMinus (q : ℂ) : ℂ := qPochhammerInfinity q q

noncomputable def cubicA (q : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2)

noncomputable def thetaT (q : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.1 * p.2 + 2 * p.2 ^ 2)

def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
def chi5 (n : ℕ) : ℤ := if n % 5 = 1 ∨ n % 5 = 4 then 1 else
  if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0
def chi7 (n : ℕ) : ℤ := if n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 then 1 else
  if n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 then -1 else 0
def principal3 (n : ℕ) : ℤ := if n % 3 = 0 then 0 else 1
def principal7 (n : ℕ) : ℤ := if n % 7 = 0 then 0 else 1

/- Printed pp.396--398 / PDF pp.397--399. -/
/-- `AB-LN-P1-C18-ENTRY-18.02.01-P01`, formula (3.12). -/
noncomputable def entry01 (q : ℂ) : Prop := printedDomain q →
  phi q ^ 4 = 1 + 8 * ∑' n : ℕ, (n + 1 : ℕ) * q ^ (n + 1) /
    (1 + (-q) ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.02-P01`, formulas (1.13)/(3.13). -/
noncomputable def entry02 (q : ℂ) : Prop := printedDomain q →
  phi q ^ 6 = 1 - 4 * (∑' n : ℕ, (-1 : ℂ) ^ n * (2 * n + 1 : ℕ) ^ 2 *
      q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))) +
    16 * ∑' n : ℕ, (n + 1 : ℕ) ^ 2 * q ^ (n + 1) /
      (1 + q ^ (2 * (n + 1)))

/-- `AB-LN-P1-C18-ENTRY-18.02.03-P01`, formulas (1.14)/(3.14). -/
noncomputable def entry03 (q : ℂ) : Prop := printedDomain q →
  phi q ^ 8 = 1 + 16 * ∑' n : ℕ, (n + 1 : ℕ) ^ 3 * q ^ (n + 1) /
    (1 - (-q) ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.04-P01`, formula (3.21). -/
noncomputable def entry04 (q : ℂ) : Prop := printedDomain q →
  psi (q ^ 4) ^ 2 = ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * n) /
    (1 - q ^ (4 * n + 2))

/-- `AB-LN-P1-C18-ENTRY-18.02.05-P01`, formula (3.22). -/
noncomputable def entry05 (q : ℂ) : Prop := printedDomain q →
  q * psi (q ^ 2) ^ 4 = ∑' n : ℕ, (2 * n + 1 : ℕ) * q ^ (2 * n + 1) /
    (1 - q ^ (4 * n + 2))

/-- `AB-LN-P1-C18-ENTRY-18.02.06-P01`, formula (3.23). `r` records the
square-root choice implicit in the half-integral powers. -/
noncomputable def entry06 (q r : ℂ) : Prop := printedDomain q ∧ r ^ 2 = q →
  r ^ 3 * psi (q ^ 2) ^ 6 =
    (1 / 16) * (∑' n : ℕ, (2 * n + 1 : ℕ) ^ 2 * r ^ (2 * n + 1) /
      (1 + q ^ (2 * n + 1))) -
    (1 / 16) * ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * n + 1 : ℕ) ^ 2 *
      r ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.07-P01`, formula (3.24). -/
noncomputable def entry07 (q : ℂ) : Prop := printedDomain q →
  q * psi q ^ 8 = ∑' n : ℕ, (n + 1 : ℕ) ^ 3 * q ^ (n + 1) /
    (1 - q ^ (2 * (n + 1)))

/- Printed pp.402--403 / PDF pp.403--404. -/
/-- `AB-LN-P1-C18-ENTRY-18.02.08-P01`, formulas (1.81)/(3.31). -/
noncomputable def entry08 (q : ℂ) : Prop := printedDomain q →
  cubicA q = 1 + 6 * ∑' n : ℕ, (chi3 (n + 1) : ℂ) * q ^ (n + 1) /
    (1 - q ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.09-P01`, formulas (1.82)/(3.32). -/
noncomputable def entry09 (q : ℂ) : Prop := printedDomain q →
  cubicA q ^ 2 = 1 + 12 * ∑' n : ℕ, (principal3 (n + 1) : ℂ) *
    (n + 1 : ℕ) * q ^ (n + 1) / (1 - q ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.10-P01`, formulas (1.83)/(3.33). -/
noncomputable def entry10 (q : ℂ) : Prop := printedDomain q →
  cubicA q ^ 3 = 1 - 9 * (∑' n : ℕ, (chi3 (n + 1) : ℂ) *
      (n + 1 : ℕ) ^ 2 * q ^ (n + 1) / (1 - q ^ (n + 1))) +
    27 * ∑' n : ℕ, (n + 1 : ℕ) ^ 2 * q ^ (n + 1) /
      (1 + q ^ (n + 1) + q ^ (2 * (n + 1)))

/-- `AB-LN-P1-C18-ENTRY-18.02.11-P01`, formulas (1.84)/(3.34). -/
noncomputable def entry11 (q : ℂ) : Prop := printedDomain q →
  cubicA q ^ 4 = 1 + 24 * (∑' n : ℕ, (n + 1 : ℕ) ^ 3 * q ^ (n + 1) /
      (1 - q ^ (n + 1))) +
    8 * ∑' n : ℕ, (3 * (n + 1) : ℕ) ^ 3 * q ^ (3 * (n + 1)) /
      (1 - q ^ (3 * (n + 1)))

/- Printed pp.403--407 / PDF pp.404--408. -/
/-- `AB-LN-P1-C18-ENTRY-18.02.12-P01`, formula (1.71). -/
noncomputable def entry12 (q : ℂ) : Prop := printedDomain q →
  phi q * phi (q ^ 7) = 1 + 2 * ∑' n : ℕ, (chi7 (n + 1) : ℂ) *
    q ^ (n + 1) / (1 - (-q) ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.13-P01`, formula (1.72). -/
noncomputable def entry13 (q : ℂ) : Prop := printedDomain q →
  q * psi q * psi (q ^ 7) = ∑' n : ℕ, (chi7 (2 * n + 1) : ℂ) *
    q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.14-P01`, formulas (1.91)/(3.41). -/
noncomputable def entry14 (q : ℂ) : Prop := printedDomain q →
  thetaT q = 1 + 2 * ∑' n : ℕ, (chi7 (n + 1) : ℂ) * q ^ (n + 1) /
    (1 - q ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.15-P01`, formulas (1.92)/(3.42). -/
noncomputable def entry15 (q : ℂ) : Prop := printedDomain q →
  thetaT q ^ 2 = 1 + 4 * ∑' n : ℕ, (principal7 (n + 1) : ℂ) *
    (n + 1 : ℕ) * q ^ (n + 1) / (1 - q ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.16-P01`, formulas (1.21)/(3.51). -/
noncomputable def entry16 (q : ℂ) : Prop := printedDomain q →
  phi (-q) ^ 3 / phi (-(q ^ 3)) = 1 - 6 * ∑' n : ℕ,
    (chi3 (n + 1) : ℂ) * q ^ (n + 1) / (1 + q ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.17-P01`, formulas (1.22)/(3.52). -/
noncomputable def entry17 (q : ℂ) : Prop := printedDomain q →
  phi (q ^ 3) ^ 3 / phi q = 1 - 2 * ∑' n : ℕ,
    (chi3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - (-q) ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.18-P01`, formulas (1.31)/(3.61). -/
noncomputable def entry18 (q : ℂ) : Prop := printedDomain q →
  psi q ^ 3 / psi (q ^ 3) = 1 + 3 * ∑' n : ℕ,
    (q ^ (6 * n + 1) / (1 - q ^ (6 * n + 1)) -
      q ^ (6 * n + 5) / (1 - q ^ (6 * n + 5)))

/-- `AB-LN-P1-C18-ENTRY-18.02.19-P01`, formulas (1.32)/(3.62). -/
noncomputable def entry19 (q : ℂ) : Prop := printedDomain q →
  q * psi (q ^ 3) ^ 3 / psi q = ∑' n : ℕ, (chi3 (n + 1) : ℂ) *
    q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))

/-- `AB-LN-P1-C18-ENTRY-18.02.20-P01`, formulas (1.41)/(3.71). -/
noncomputable def entry20 (q : ℂ) : Prop := printedDomain q →
  fMinus q ^ 3 / fMinus (q ^ 3) = 1 - 3 * (∑' n : ℕ,
      (chi3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))) +
    9 * ∑' n : ℕ, (chi3 (n + 1) : ℂ) * q ^ (3 * (n + 1)) /
      (1 - q ^ (3 * (n + 1)))

/-- `AB-LN-P1-C18-ENTRY-18.02.21-P01`, formulas (1.42)/(3.72). -/
noncomputable def entry21 (q : ℂ) : Prop := printedDomain q →
  q * fMinus (q ^ 9) ^ 3 / fMinus (q ^ 3) =
    (∑' n : ℕ, (chi3 (n + 1) : ℂ) * q ^ (n + 1) /
      (1 - q ^ (n + 1))) -
    ∑' n : ℕ, (chi3 (n + 1) : ℂ) * q ^ (3 * (n + 1)) /
      (1 - q ^ (3 * (n + 1)))

/-- `AB-LN-P1-C18-ENTRY-18.02.22-P01`, formulas (1.51)/(3.81). -/
noncomputable def entry22 (q : ℂ) : Prop := printedDomain q →
  fMinus q ^ 5 / fMinus (q ^ 5) = 1 - 5 * ∑' n : ℕ,
    (chi5 (n + 1) : ℂ) * (n + 1 : ℕ) * q ^ (n + 1) /
      (1 - q ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.23-P01`, formulas (1.52)/(3.82). -/
noncomputable def entry23 (q : ℂ) : Prop := printedDomain q →
  q * fMinus (q ^ 5) ^ 5 / fMinus q = ∑' n : ℕ,
    (chi5 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1)) ^ 2

/-- `AB-LN-P1-C18-ENTRY-18.02.24-P01`, formula (1.61). -/
noncomputable def entry24 (q : ℂ) : Prop := printedDomain q →
  phi q * phi (q ^ 3) = 1 + 2 * ∑' n : ℕ, (chi3 (n + 1) : ℂ) *
    q ^ (n + 1) / (1 + (-q) ^ (n + 1))

/-- `AB-LN-P1-C18-ENTRY-18.02.25-P01`, formula (1.62). -/
noncomputable def entry25 (q : ℂ) : Prop := printedDomain q →
  phi q ^ 2 * phi (q ^ 3) ^ 2 = 1 + 4 * ∑' n : ℕ,
    (principal3 (n + 1) : ℂ) * (n + 1 : ℕ) * q ^ (n + 1) /
      (1 - (-q) ^ (n + 1))

end RNotes.PartI.Chapter18


