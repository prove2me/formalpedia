-- Prove2me | Definitions.hex_7c.hex_d4.Def_RNotes_PartI_Chapter08_Entry_8_2_1
-- name    : RNotes_PartI_Chapter08_Entry_8_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:19:51.79001+00:00
-- url     : https://prove2.me/theorems/7cd4d124-9d19-5466-a264-191e8747fb7a
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_1 of the rnote repository at 10f18208.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Part I, Entry 8.2.1

Source: Andrews--Berndt, printed page 203 (one-based PDF page 209), equation
(8.2.10). Candidate: `AB-LN-P1-C08-ENTRY-08.02.01-P01`.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_1

open scoped BigOperators

/-- Finite and infinite q-Pochhammer symbols in the argument/base order used
by the source. -/
def qPoch (a q : ℂ) (n : ℕ) : ℂ := ∏ k ∈ Finset.range n, (1 - a * q ^ k)
noncomputable def qPochInf (a q : ℂ) : ℂ := ∏' k : ℕ, (1 - a * q ^ k)
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Ordinary quotient regularity for every denominator in the displayed
series; this premise is implicit in the printed notation. -/
def Regular (q : ℂ) : Prop := ∀ n, qPoch (q ^ 3) (q ^ 3) n ≠ 0

/-- `AB-LN-P1-C08-ENTRY-08.02.01-P01`, equation (8.2.10). -/
noncomputable def literalStatement (q : ℂ) : Prop :=
  ‖q‖ < 1 → Regular q →
    (∑' n : ℕ, (-omega) ^ n * q ^ (n * (n + 1) / 2) * qPoch (omega * q) q n /
      qPoch (q ^ 3) (q ^ 3) n) =
      qPochInf (omega * q) q * qPochInf (q ^ 2) (q ^ 3)

end RNotes.PartI.Chapter08.Entry_8_2_1


