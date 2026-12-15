-- Prove2me | Definitions.hex_e5.hex_5b.Def_RNotes_PartI_Chapter15_Entry_15_9_1
-- name    : RNotes_PartI_Chapter15_Entry_15_9_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:58:40.798522+00:00
-- url     : https://prove2.me/theorems/e55b9528-ca3f-5191-95f8-60d77e112f6e
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_9_1
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_9_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_9_1 of the rnote repository at 4d5ddaa8.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_87.hex_b4.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Real
import Definitions.hex_42.hex_76.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Analytic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 15.9.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 15.9.1.
The statement is the proposition `RNotes.PartI.Chapter15.entry_15_9_1` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter15.Entry_15_9_1

open RNotes RNotes.PartI.Chapter15

/-- Entry 15.9.1: `entry_15_9_1` holds for all parameters. -/
theorem entry_15_9_1 (q : ℝ) : RNotes.PartI.Chapter15.entry_15_9_1 q := by
  apply RNotes.PartI.Chapter15.Entry1591Real.entry_of_squared_derivative ?_ q
  intro x hx
  exact RNotes.PartI.Chapter15.Entry1591Analytic.squared_derivative x hx.1
    (hx.2.trans RNotes.PartI.Chapter15.Entry1591Real.qStar_lt_one)

end RNotes.PartI.Chapter15.Entry_15_9_1


