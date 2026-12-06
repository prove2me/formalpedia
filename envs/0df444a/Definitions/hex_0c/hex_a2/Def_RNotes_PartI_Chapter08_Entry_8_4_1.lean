-- Prove2me | Definitions.hex_0c.hex_a2.Def_RNotes_PartI_Chapter08_Entry_8_4_1
-- name    : RNotes_PartI_Chapter08_Entry_8_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:20:47.764927+00:00
-- url     : https://prove2.me/theorems/0ca2beff-a42a-5439-b766-8a2547cc394b
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_4_1
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_4_1 of the rnote repository at 10f18208.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Part I, Entry 8.4.1

Source: Andrews--Berndt, printed pages 213--214 (one-based PDF pages
219--220), equations (8.4.1)--(8.4.3). Candidates:
`AB-LN-P1-C08-ENTRY-08.04.01-P01` and `...-P02`.
-/

namespace RNotes.PartI.Chapter08.Entry_8_4_1

open Filter

noncomputable def qPochInf (a q : ℂ) : ℂ := ∏' k : ℕ, (1 - a * q ^ k)
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Backwards truncation of (8.4.2), whose partial numerators alternate
`-omega*q^n` and `-omega^2*q^n`. -/
noncomputable def firstTail (q : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | n + 1, k => 1 - (if Even k then omega ^ 2 else omega) * q ^ ((k + 1) / 2) /
      firstTail q n (k + 1)

/-- Backwards truncation of (8.4.3). -/
noncomputable def secondTail (q : ℂ) : ℕ → ℕ → ℂ
  | 0, k => 1 + q ^ (-(k : ℤ))
  | n + 1, k => 1 + q ^ (-(k : ℤ)) - 1 / secondTail q n (k + 1)

/-- `AB-LN-P1-C08-ENTRY-08.04.01-P01`, equality of (8.4.1) and (8.4.2). -/
noncomputable def part01LiteralStatement (q : ℂ) : Prop :=
  ‖q‖ < 1 → qPochInf (q ^ 2) (q ^ 3) ≠ 0 →
    limUnder atTop (fun n => 1 / firstTail q n 1) =
      -omega ^ 2 - omega * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3)

/-- `AB-LN-P1-C08-ENTRY-08.04.01-P02`, equality of (8.4.1) and (8.4.3). -/
noncomputable def part02LiteralStatement (q : ℂ) : Prop :=
  q ≠ 0 → ‖q‖ < 1 → qPochInf (q ^ 2) (q ^ 3) ≠ 0 →
    1 + omega / limUnder atTop (fun n => secondTail q n 1) =
      -omega ^ 2 - omega * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3)

end RNotes.PartI.Chapter08.Entry_8_4_1


