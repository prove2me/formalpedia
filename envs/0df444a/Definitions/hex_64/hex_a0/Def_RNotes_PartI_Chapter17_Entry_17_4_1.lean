-- Prove2me | Definitions.hex_64.hex_a0.Def_RNotes_PartI_Chapter17_Entry_17_4_1
-- name    : RNotes_PartI_Chapter17_Entry_17_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:04:13.423511+00:00
-- url     : https://prove2.me/theorems/64a043e4-cdef-51ca-a707-9dc59c39b1a5
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_4_1
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_4_1 of the rnote repository at 70aab5fc.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_78.hex_71.Def_RNotes_PartI_Chapter17_Entry_17_3_11
import Definitions.hex_c4.hex_3a.Def_RNotes_PartI_Chapter17_Entry_17_3_14

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.4.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.4.1.
The statement is the proposition `RNotes.PartI.Chapter17.e17401` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_4_1

open RNotes RNotes.PartI.Chapter17

/-- Entry 17.4.1: `e17401` holds for all parameters. -/
theorem entry_17_4_1 (a b:ℝ) : RNotes.PartI.Chapter17.e17401 a b := by
  unfold e17401
  intro h
  have hAB : A a b + B a b = 1 :=
    RNotes.PartI.Chapter17.Entry_17_3_11.entry_17_3_11 a b h
  have hS : S a b = A a b + B a b - C a b :=
    RNotes.PartI.Chapter17.Entry_17_3_14.entry_17_3_14 a b h
  have hP : P a b = 0 := by
    unfold P
    linarith only [hAB]
  have hQ : Q a b = 0 := by
    unfold Q
    linarith only [hS]
  simp [hP, hQ]

end RNotes.PartI.Chapter17.Entry_17_4_1


