-- Prove2me | Definitions.hex_79.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_3_1
-- name    : RNotes_PartI_Chapter08_Entry_8_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:20:37.435007+00:00
-- url     : https://prove2.me/theorems/798bdfe8-f1c4-5ee7-a24f-48547c9b56f4
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_3_1 of the rnote repository at 10f18208.

import Mathlib
import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Part I, Entry 8.3.1

Source: Andrews--Berndt, printed page 211 (one-based PDF page 217), equation
(8.3.4). Candidate: `AB-LN-P1-C08-ENTRY-08.03.01-P01`.

This is the specialization of Entry 8.2.2 with a = omega. When a = omega,
Omega = 0 (since 1 - omega * omega^2 = 1 - omega^3 = 0), and the three
residue-class limits collapse to a single limit.
-/

namespace RNotes.PartI.Chapter08.Entry_8_3_1

open Filter

noncomputable def qPochInf (a q : ℂ) : ℂ := ∏' k : ℕ, (1 - a * q ^ k)
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `AB-LN-P1-C08-ENTRY-08.03.01-P01`, the specialization `a=omega`.
The condition `qPochInf q (q^3) ≠ 0` follows from `‖q‖ < 1` and is not
exposed as a separate assumption. -/
noncomputable def literalStatement (q : ℂ) : Prop :=
  ‖q‖ < 1 →
    Tendsto (fun n : ℕ => RNotes.PartI.Chapter08.Entry_8_2_2.approximant q (RNotes.PartI.Chapter08.Entry_8_2_2.omega) (n + 1)) atTop
      (nhds (-omega * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3)))

end RNotes.PartI.Chapter08.Entry_8_3_1


