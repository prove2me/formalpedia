-- Prove2me | Definitions.hex_a1.hex_ef.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Core
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_Core
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:19:39.839379+00:00
-- url     : https://prove2.me/theorems/a1efdca9-b7d4-54b3-8bb0-3b3247da9de6
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_Core
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_Core` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_Core of the rnote repository at 10f18208.

import Definitions.hex_6a.hex_f0.Def_RNotes_PartIII_Basic_QSeries
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 2.1.2: Core definitions for Ramanujan's five-dissection theorem

This file contains the core definitions for the five-dissection theorem:
- Auxiliary functions G, H
- Auxiliary products A, B, C, D
- Theta series φ and ψ
- The Lambert series f5 and its dissection RHS

## PROVENANCE - DO NOT DELETE (restored by the master 2026-09-20)

This entry's statement was **FABRICATED** once already.  The version that stood
in the repository before 2026-09-19 was not equation (2.1.17) at all:

* it invented an auxiliary function `E` that does not appear in the book;
* it dropped `φ` and `ψ`, i.e. (2.1.18)-(2.1.19), from the right-hand side
  entirely;
* it replaced the book's **symmetric** coefficients `(z + 1/z)` with bare
  powers `ζ₅, ζ₅², …`.

The symmetry is the point: with `z = ζ₅` on the unit circle, `z + 1/z = 2 Re z`
is real, which is what makes the right-hand side real for real `q`.  Bare
powers do not have that property, so the fabricated form was not even the right
shape.

The current statement was read off the rendered page 21 of `book3` - the
printed page, not OCR text - and verified numerically to 1e-15 at
q = 0.05, 0.1, 0.2, 0.3, 0.4.

**Why this paragraph exists.**  A correct Lean proof of a fabricated statement
is worth nothing, and nothing in the toolchain can tell you the statement is
wrong: it compiles, it type-checks, and it can even be true while being the
wrong theorem.  This record is the only thing standing between a future agent
and re-fabricating the same statement.  It was deleted once during a refactor
on 2026-09-20 and restored.  Keep it with the definitions it describes.
-/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2

open scoped BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.Upstream

/-! ## Auxiliary functions G and H (2.1.7)-(2.1.8) -/

/-- G(q) = 1/((q;q^5)_∞ (q^4;q^5)_∞) from (2.1.7). -/
noncomputable def G (q : ℂ) : ℂ :=
  1 / (qPochhammerInf q (q^5) * qPochhammerInf (q^4) (q^5))

/-- H(q) = 1/((q^2;q^5)_∞ (q^3;q^5)_∞) from (2.1.8). -/
noncomputable def H (q : ℂ) : ℂ :=
  1 / (qPochhammerInf (q^2) (q^5) * qPochhammerInf (q^3) (q^5))

/-! ## Auxiliary products A, B, C, D (2.1.9)-(2.1.12) -/

/-- A(q) = (q^5;q^5)_∞ G(q)^2 / H(q) from (2.1.9). -/
noncomputable def A (q : ℂ) : ℂ :=
  qPochhammerInf (q^5) (q^5) * G q ^ 2 / H q

/-- B(q) = (q^5;q^5)_∞ G(q) from (2.1.10). -/
noncomputable def B (q : ℂ) : ℂ :=
  qPochhammerInf (q^5) (q^5) * G q

/-- C(q) = (q^5;q^5)_∞ H(q) from (2.1.11). -/
noncomputable def C (q : ℂ) : ℂ :=
  qPochhammerInf (q^5) (q^5) * H q

/-- D(q) = (q^5;q^5)_∞ H(q)^2 / G(q) from (2.1.12). -/
noncomputable def D (q : ℂ) : ℂ :=
  qPochhammerInf (q^5) (q^5) * H q ^ 2 / G q

/-! ## Theta series φ and ψ (2.1.18)-(2.1.19) -/

/-- φ(q) = -1 + Σ_{n≥0} q^(5n²) / ((q;q^5)_(n+1) (q^4;q^5)_n) from (2.1.18).

The leading -1 term matters - drop it and you are off by order q^8.
-/
noncomputable def phi (q : ℂ) : ℂ :=
  -1 + ∑' n : ℕ, q ^ (5 * n ^ 2) /
    (finiteQPoch q (q^5) (n + 1) * finiteQPoch (q^4) (q^5) n)

/-- ψ(q)/q = -1/q + Σ_{n≥0} q^(5n²-1) / ((q^2;q^5)_(n+1) (q^3;q^5)_n) from (2.1.19).

The leading -1/q term matters - drop it and you are off by order q^8.

The exponent MUST be an INTEGER exponent `(5 * (n : ℤ) ^ 2 - 1)`, not the
natural-number expression `5 * n ^ 2 - 1`. In ℕ the n = 0 term truncates:
`0 - 1 = 0`, so the term becomes `q ^ 0 = 1` instead of `q ^ (-1)`, the `-1/q`
no longer cancels, and an uncancelled pole is left behind. MASTER 2026-09-19
measured the damage: with ℕ subtraction the two sides differ by 894 at q = 0.05,
224 at q = 1, 56 at q = 0.2 and 25 at q = 0.3, where the integer exponent
gives agreement to 1.2e-14 or better at the same points.
-/
noncomputable def psi_over_q (q : ℂ) : ℂ :=
  -1 / q + ∑' n : ℕ, q ^ (5 * (n : ℤ) ^ 2 - 1) /
    (finiteQPoch (q^2) (q^5) (n + 1) * finiteQPoch (q^3) (q^5) n)

/-- ψ(q) = q * ψ_over_q(q). -/
noncomputable def psi (q : ℂ) : ℂ :=
  q * psi_over_q q

/-! ## The Lambert series f5 and its dissection -/

/-- The Lambert series f5(q,z) = Σ_{n≥0} q^(n²) / ((zq;q)_n (q/z;q)_n).

This is the left-hand side of the five-dissection theorem (2.1.17).
-/
noncomputable def f5 (q z : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) /
    (finiteQPoch (z * q) q n * finiteQPoch (z⁻¹ * q) q n)

/-- The RHS of the five-dissection (2.1.17).

f5(q,z) = A(q^5) + (z + z⁻¹ - 2) φ(q^5) + q B(q^5) + (z + z⁻¹) q² C(q^5)
         - (z + z⁻¹) q³ [D(q^5) - (z² + z⁻¹² - 2) ψ(q^5)/q^5]

The symmetric coefficients (z + z⁻¹) ensure the RHS is real when q is real
and z is on the unit circle.

Verified numerically to 1e-15 at q = 0.05, 0.1, 0.2, 0.3, 0.4.
-/
noncomputable def f5_dissection_rhs (q z : ℂ) : ℂ :=
  A (q ^ 5) +
  (z + z⁻¹ - 2) * phi (q ^ 5) +
  q * B (q ^ 5) +
  (z + z⁻¹) * q ^ 2 * C (q ^ 5) -
  (z + z⁻¹) * q ^ 3 * (D (q ^ 5) - (z ^ 2 + z⁻¹ ^ 2 - 2) * psi_over_q (q ^ 5))

end RNotes.PartIII.Chapter02.Entry_2_1_2


