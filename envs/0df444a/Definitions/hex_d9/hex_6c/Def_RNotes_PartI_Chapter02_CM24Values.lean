-- Prove2me | Definitions.hex_d9.hex_6c.Def_RNotes_PartI_Chapter02_CM24Values
-- name    : RNotes_PartI_Chapter02_CM24Values
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:58:38.802209+00:00
-- url     : https://prove2.me/theorems/d96cef97-3ed5-5f66-96bc-83eb5d05c2ab
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.CM24Values
-- statement:
--   Support module `RNotes.PartI.Chapter02.CM24Values` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.CM24Values of the rnote repository at 10f18208.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Values used by Entries 2.4.2-2.4.4 and their K reduction

The definitions `Entry_2_4_2.a`, `Entry_2_4_2.b`, `Entry_2_4_2.K9`, `Entry_2_4_3.A1sq` and `Entry_2_4_4.A1sq`,
moved here verbatim (same names) from the entry files so that `CM24KReduction` can use them without importing
the entries, which import it (an import cycle until 2026-12-03).
-/

namespace RNotes.PartI.Chapter02.Entry_2_4_2

/-- `a = 2√15`. -/
noncomputable def a : ℝ := 2 * Real.sqrt 15

/-- `b = 3√5 - 1`. -/
noncomputable def b : ℝ := 3 * Real.sqrt 5 - 1

/-- The K value at a = sqrt(9/5). -/
noncomputable def K9 : ℝ := (a + b) / (a - b) * (5 * Real.sqrt 5)

end RNotes.PartI.Chapter02.Entry_2_4_2

namespace RNotes.PartI.Chapter02.Entry_2_4_3

/-- The printed value of `A_1'^2`.  Only `A_1'^2` is specified by the source, and
`A_1'^6 = (A_1'^2)^3`. -/
noncomputable def A1sq : ℝ :=
  (Real.sqrt (3 * Real.sqrt 5 + 7) - Real.sqrt (3 * Real.sqrt 5 - 1)) /
    (Real.sqrt (9 * Real.sqrt 5 + 27) - Real.sqrt (9 * Real.sqrt 5 + 19)) * Real.sqrt 5

end RNotes.PartI.Chapter02.Entry_2_4_3

namespace RNotes.PartI.Chapter02.Entry_2_4_4

/-- The printed value of `A_1'^2`.  Only `A_1'^2` is specified by the source, and
`A_1'^6 = (A_1'^2)^3`. -/
noncomputable def A1sq : ℝ :=
  (Real.sqrt (Real.sqrt 65 + 7) - Real.sqrt (Real.sqrt 65 - 1)) /
    (Real.sqrt (Real.sqrt 65 + 9) - Real.sqrt (Real.sqrt 65 + 7)) * (Real.sqrt 5 / 2)

end RNotes.PartI.Chapter02.Entry_2_4_4


