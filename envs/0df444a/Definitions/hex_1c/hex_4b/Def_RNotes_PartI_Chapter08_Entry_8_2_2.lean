-- Prove2me | Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:20:03.037135+00:00
-- url     : https://prove2.me/theorems/1c4b3cc5-f74e-57f7-8302-55729f192d4d
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2 of the rnote repository at 10f18208.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Part I, Entry 8.2.2

Source: Andrews--Berndt, printed pages 208--210 (one-based PDF pages
214--216). Candidate: `AB-LN-P1-C08-ENTRY-08.02.02-P01`.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2

open Filter

noncomputable def qPochInf (a q : ℂ) : ℂ := ∏' k : ℕ, (1 - a * q ^ k)
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Backwards evaluation of Ramanujan's finite continued fraction, whose last
denominator is shifted by `a`. -/
noncomputable def tail (q a : ℂ) : ℕ → ℕ → ℂ
  | 0, k => 1 + q ^ k + a
  | n + 1, k => 1 + q ^ k - 1 / tail q a n (k + 1)

/-- The source's `N`th approximant, ending at the denominator
`1 + q^(N-1) + a`.  Thus `N = 2` has just the denominator `1+q+a`,
and every increase of `N` inserts one unshifted denominator before the final
`a`-shifted denominator. -/
noncomputable def approximant (q a : ℂ) (N : ℕ) : ℂ :=
  1 / (1 - 1 / tail q a (N - 2) 1)

/-- The parameter `Omega` printed in Entry 8.2.2. -/
noncomputable def Omega (q a : ℂ) : ℂ :=
  (1 - a * omega ^ 2) / (1 - a * omega) *
    qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q

/-- The right side of Entry 8.2.2 for the integer representative
`epsilon ∈ {-1,0,1}` of the residue class of `N-1` modulo three. -/
noncomputable def residueLimit (q a : ℂ) (epsilon : ℤ) : ℂ :=
  -omega ^ 2 * (Omega q a - omega ^ (epsilon + 1)) /
      (Omega q a - omega ^ (epsilon - 1)) *
    qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3)

/-- `AB-LN-P1-C08-ENTRY-08.02.02-P01`: the three residue-class limits.
All displayed infinite-product denominators are required to be nonzero. -/
noncomputable def literalStatement (q a : ℂ) : Prop :=
  ‖q‖ < 1 → 1 - a * omega ≠ 0 → qPochInf (omega * q) q ≠ 0 →
    qPochInf q (q ^ 3) ≠ 0 →
    Omega q a - omega ^ ((-1 : ℤ) - 1) ≠ 0 →
    Omega q a - omega ^ ((0 : ℤ) - 1) ≠ 0 →
    Omega q a - omega ^ ((1 : ℤ) - 1) ≠ 0 →
      Tendsto (fun v : ℕ => approximant q a (3 * v)) atTop
          (nhds (residueLimit q a (-1))) ∧
      Tendsto (fun v : ℕ => approximant q a (3 * v + 1)) atTop
          (nhds (residueLimit q a 0)) ∧
      Tendsto (fun v : ℕ => approximant q a (3 * v + 2)) atTop
          (nhds (residueLimit q a 1))

end RNotes.PartI.Chapter08.Entry_8_2_2


