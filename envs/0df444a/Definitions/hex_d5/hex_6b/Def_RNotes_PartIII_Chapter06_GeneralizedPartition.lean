-- Prove2me | Definitions.hex_d5.hex_6b.Def_RNotes_PartIII_Chapter06_GeneralizedPartition
-- name    : RNotes_PartIII_Chapter06_GeneralizedPartition
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:57:43.367177+00:00
-- url     : https://prove2.me/theorems/d56b2166-922a-5051-a11d-73cdc54afae6
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.GeneralizedPartition
-- statement:
--   Support module `RNotes.PartIII.Chapter06.GeneralizedPartition` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.GeneralizedPartition of the rnote repository at 10f18208.

import Mathlib
import Definitions.hex_c9.hex_48.Def_RNotesQseries_Chapter19_Section5

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The generalized partition function `p_r(n)` (Part III, §6.5)

Andrews–Berndt, Part III, printed page 195 (one-based PDF page 204 of
`book3 partition function.pdf`):

    1/(q;q)_∞^r = Σ_{n≥0} p_r(n) qⁿ,   |q| < 1,

for any integer `r`.  Negative `r` is used in the chapter: `p_{-6}` is the
coefficient sequence of `(q;q)_∞⁶` (Entry 6.5.3), and `p_{δϖ-4}` with `δ ≤ 0`
is a coefficient of a positive power of `(q;q)_∞` (Entry 6.5.1).

We work with formal power series over `ℤ`.  `(q;q)_∞` is
`RNotesQseries.PartIV.Ch19.qPochInfPS ℤ`, whose constant coefficient is
`1`, so `invOfUnit _ 1` is its genuine inverse.

A negative argument gives `0`.  The book relies on this convention: in
Entry 6.5.1 the index `nϖ − (ϖ+1)/6` is negative at `n = 0`.

Master, 2026-09-22, from the rendered printed pages.
-/

namespace RNotes.PartIII.Chapter06.GeneralizedPartition

open RNotesQseries.PartIV.Ch19 PowerSeries

/-- `(q;q)_∞ ^ s` for an integer exponent `s`, as a formal power series over `ℤ`. -/
noncomputable def eulerZPow (s : ℤ) : PowerSeries ℤ :=
  if 0 ≤ s then qPochInfPS ℤ ^ s.toNat
  else invOfUnit (qPochInfPS ℤ ^ (-s).toNat) 1

/-- `p_r(m)`: the coefficient of `q^m` in `1/(q;q)_∞^r`, and `0` for `m < 0`. -/
noncomputable def genPartition (r : ℤ) (m : ℤ) : ℤ :=
  if m < 0 then 0 else coeff m.toNat (eulerZPow (-r))

end RNotes.PartIII.Chapter06.GeneralizedPartition


