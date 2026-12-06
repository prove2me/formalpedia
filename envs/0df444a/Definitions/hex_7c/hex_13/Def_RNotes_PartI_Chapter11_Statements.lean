-- Prove2me | Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
-- name    : RNotes_PartI_Chapter11_Statements
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:25:24.844771+00:00
-- url     : https://prove2.me/theorems/7c13f9a8-b1d7-5337-8a66-e54ced4675ce
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Statements
-- statement:
--   Support module `RNotes.PartI.Chapter11.Statements` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Statements of the rnote repository at 163a232e.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 11: statement-first source layer

Source: Andrews--Berndt, printed pages 252--257, one-based PDF pages
256--261, Entries 11.2.1--11.5.1. Candidate IDs are attached to every
author-counted part below. These definitions transcribe the displayed
identities without asserting proofs.
-/

namespace RNotes.PartI.Chapter11

open RNotes
open scoped BigOperators

/-- The finite product `(a;q)_n`, with the source's zero-based factors. -/
def poch (a q : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - a * q ^ j)

/-- The standing analytic disk used by the chapter's q-series. -/
def printedDomain (q : ℂ) : Prop := ‖q‖ < 1

noncomputable def G (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / poch q q n

noncomputable def H (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2 + n) / poch q q n

noncomputable def G6 (q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 3) (q ^ 6) ^ 2 *
    qPochhammerInfinity (q ^ 6) (q ^ 6)

noncomputable def H6 (q : ℂ) : ℂ :=
  qPochhammerInfinity q (q ^ 6) * qPochhammerInfinity (q ^ 5) (q ^ 6) *
    qPochhammerInfinity (q ^ 6) (q ^ 6)

noncomputable def J6 (q : ℂ) : ℂ :=
  qPochhammerInfinity (-q) (q ^ 3) *
    qPochhammerInfinity (-(q ^ 2)) (q ^ 3) *
    qPochhammerInfinity (q ^ 3) (q ^ 3)

noncomputable def phi (q : ℂ) : ℂ := ∑' n : ℤ, q ^ (n ^ 2)

/-- Ramanujan's bilateral theta `f(a,b)`. -/
noncomputable def theta (a b : ℂ) : ℂ :=
  ∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)

namespace Entry_11_2_1

/- Source: printed p.252 / PDF p.256, equations (11.2.1)--(11.2.4). -/
/-- `AB-LN-P1-C11-ENTRY-11.02.01-P01`. -/
noncomputable def part01 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, q ^ (n ^ 2) / poch q q (2 * n)) =
    G (q ^ 4) / qPochhammerInfinity q (q ^ 2)
/-- `AB-LN-P1-C11-ENTRY-11.02.01-P02`. -/
noncomputable def part02 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, q ^ (n ^ 2 + n) / poch q q (2 * n + 1)) =
    H (-q) / qPochhammerInfinity q (q ^ 2)
/-- `AB-LN-P1-C11-ENTRY-11.02.01-P03`. -/
noncomputable def part03 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, q ^ (n ^ 2 + n) / poch q q (2 * n)) =
    G (-q) / qPochhammerInfinity q (q ^ 2)
/-- `AB-LN-P1-C11-ENTRY-11.02.01-P04`. -/
noncomputable def part04 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, q ^ (n ^ 2 + 2 * n) / poch q q (2 * n + 1)) =
    H (q ^ 4) / qPochhammerInfinity q (q ^ 2)

end Entry_11_2_1

namespace Entry_11_2_2

/- Source: printed pp.252--253 / PDF pp.256--257, equations
(11.2.5)--(11.2.7). -/
/-- `AB-LN-P1-C11-ENTRY-11.02.02-P01`. -/
noncomputable def part01 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2) /
    (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) n)) =
    G q / qPochhammerInfinity (-q) q
/-- `AB-LN-P1-C11-ENTRY-11.02.02-P02`. -/
noncomputable def part02 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 - 2 * n) /
    (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) n)) =
    H q / qPochhammerInfinity (-q) q
/-- `AB-LN-P1-C11-ENTRY-11.02.02-P03`. -/
noncomputable def part03 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) /
    (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) (n + 1))) =
    H q / qPochhammerInfinity (-q) q

end Entry_11_2_2

namespace Entry_11_3

/- Source: printed pp.254--256 / PDF pp.258--260, equations
(11.3.4)--(11.3.10). -/
/-- `AB-LN-P1-C11-ENTRY-11.03.01-P01`. -/
noncomputable def entry01 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, poch (-q) (q ^ 2) n * q ^ (n ^ 2) / poch q q (2 * n)) =
    G6 (q ^ 2) / qPochhammerInfinity q q
/-- `AB-LN-P1-C11-ENTRY-11.03.02-P01`. -/
noncomputable def entry02 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, poch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1)) /
    poch q q (2 * n + 1)) = H6 (-q) / phi (-(q ^ 2))
/-- `AB-LN-P1-C11-ENTRY-11.03.03-P01`. -/
noncomputable def entry03 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, poch (-(q ^ 2)) (q ^ 2) n * q ^ n /
    poch q q (2 * n + 1)) = H6 (q ^ 2) / phi (-q)
/-- `AB-LN-P1-C11-ENTRY-11.03.04-P01`; the book identifies Ramanujan's
lost-notebook version as incorrectly stated, so this records the corrected
display printed by Andrews--Berndt. -/
noncomputable def entry04Corrected (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, poch (-q) q (2 * n) * q ^ n /
    (poch q q n * poch (-q) q n)) = H6 q / phi (-q)
/-- `AB-LN-P1-C11-ENTRY-11.03.05-P01`. -/
noncomputable def entry05 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, poch (-q) (q ^ 2) n * q ^ n / poch q q (2 * n)) =
    J6 (-q) / phi (-q)

end Entry_11_3

namespace Entry_11_4_1

/- Source: printed p.256 / PDF p.260, equations (11.4.1)--(11.4.3). -/
/-- The source uses half-integral powers. `r` explicitly records the chosen
square root, avoiding an unstated branch convention. -/
def rootDomain (q r : ℂ) : Prop := printedDomain q ∧ r ^ 2 = q
/-- `AB-LN-P1-C11-ENTRY-11.04.01-P01`. -/
noncomputable def part01 (q r : ℂ) : Prop := rootDomain q r →
  (∑' n : ℕ, q ^ (2 * n * (n + 1)) /
    (poch (-q) (q ^ 2) n * poch (q ^ 4) (q ^ 4) n)) =
    theta (-(r ^ 5)) (-q) / qPochhammerInfinity (q ^ 2) (q ^ 2)
/-- `AB-LN-P1-C11-ENTRY-11.04.01-P02`. -/
noncomputable def part02 (q r : ℂ) : Prop := rootDomain q r →
  (∑' n : ℕ, q ^ (2 * n ^ 2) /
    (poch (-q) (q ^ 2) n * poch (q ^ 4) (q ^ 4) n)) =
    theta (-(q ^ 2)) (-(r ^ 3)) / qPochhammerInfinity (q ^ 2) (q ^ 2)
/-- `AB-LN-P1-C11-ENTRY-11.04.01-P03`. -/
noncomputable def part03 (q r : ℂ) : Prop := rootDomain q r →
  (∑' n : ℕ, q ^ (2 * n * (n + 1)) /
    (poch (-q) (q ^ 2) (n + 1) * poch (q ^ 4) (q ^ 4) n)) =
    theta (-(q ^ 3)) (-r) / qPochhammerInfinity (q ^ 2) (q ^ 2)

end Entry_11_4_1

namespace Entry_11_5_1

/- Source: printed p.257 / PDF p.261, equations (11.5.3)--(11.5.5). -/
/-- `AB-LN-P1-C11-ENTRY-11.05.01-P01`. -/
noncomputable def part01 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * poch (-q) (q ^ 2) n *
    q ^ (n * (n + 1) / 2) / poch (q ^ (n + 1)) q (n + 1)) =
  ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) * (1 + q ^ (6 * n + 3))
/-- `AB-LN-P1-C11-ENTRY-11.05.01-P02`. -/
noncomputable def part02 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * poch (-q) (q ^ 2) n *
    q ^ (n * (n + 3) / 2) / poch (q ^ (n + 1)) q (n + 1)) =
  ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) * (1 + q ^ (2 * n + 1))
/- Equation (11.5.5) is the third display grouped under Entry 11.5.1 in the
modern text, but the current Location Guide candidate expands this entry to
only two author-counted parts. It is retained here without inventing `P03`;
the occurrence/count reconciliation remains pending. -/
noncomputable def part03 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * poch (q ^ (4 * n + 6)) (q ^ 4) n *
    q ^ (2 * n * (n + 1)) / poch (-q) q (4 * n + 2)) =
  ∑' n : ℕ, q ^ (4 * n ^ 2 + 3 * n) * (1 - q ^ (2 * n + 1))

end Entry_11_5_1

end RNotes.PartI.Chapter11


