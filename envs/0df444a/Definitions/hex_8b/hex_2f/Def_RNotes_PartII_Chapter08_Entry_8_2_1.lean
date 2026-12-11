-- Prove2me | Definitions.hex_8b.hex_2f.Def_RNotes_PartII_Chapter08_Entry_8_2_1
-- name    : RNotes_PartII_Chapter08_Entry_8_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:12:03.356041+00:00
-- url     : https://prove2.me/theorems/8b2f647d-1700-519b-a949-e767e28351aa
-- title:
--   Lost Notebook formalization support module PartII.Chapter08.Entry_8_2_1
-- statement:
--   Support module `RNotes.PartII.Chapter08.Entry_8_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter08.Entry_8_2_1 of the rnote repository at 0b235231.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_68.hex_8d.Def_RNotes_PartII_Chapter07_Entry_7_2_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 8.2.1

Source: Andrews--Berndt, printed page 177, equations (8.2.6)--(8.2.9).
The four candidate parts map to those equations in order.
-/

namespace RNotes.PartII.Chapter08.Entry_8_2_1

open RNotes

def printedDomain (q r : ℂ) : Prop :=
  ‖q‖ < 1 ∧ r ^ 3 = q

noncomputable def A (q : ℂ) : ℂ :=
  ramanujanTheta (-q ^ 7) (-q ^ 8)

noncomputable def B (q : ℂ) : ℂ :=
  q * ramanujanTheta (-q ^ 2) (-q ^ 13)

noncomputable def eulerFunction (q : ℂ) : ℂ :=
  qPochhammerInfinity q q

/-- `AB-LN-P2-C08-ENTRY-08.02.01-P01`, equation (8.2.6). -/
noncomputable def part01LiteralStatement (q : ℂ) : Prop :=
  A q + B q =
    ramanujanTheta (-q ^ 2) (-q ^ 3) /
      ramanujanTheta (-q) (-q ^ 4) * eulerFunction (q ^ 5)

/-- `AB-LN-P2-C08-ENTRY-08.02.01-P02`, equation (8.2.7). -/
noncomputable def part02LiteralStatement (q r : ℂ) : Prop :=
  A q - B q =
    ramanujanTheta (-r ^ 2) (-q) +
      r ^ 2 * ramanujanTheta (-q ^ 3) (-q ^ 12)

/-- `AB-LN-P2-C08-ENTRY-08.02.01-P03`, equation (8.2.8). -/
noncomputable def part03LiteralStatement (q : ℂ) : Prop :=
  A q ^ 3 + B q ^ 3 =
    ramanujanTheta (-q ^ 6) (-q ^ 9) /
      ramanujanTheta (-q ^ 3) (-q ^ 12) * eulerFunction (q ^ 5) ^ 3

/-- `AB-LN-P2-C08-ENTRY-08.02.01-P04`, equation (8.2.9). -/
noncomputable def part04LiteralStatement (q : ℂ) : Prop :=
  (A q - B q) ^ 3 =
    ramanujanTheta (-q ^ 2) (-q ^ 3) *
        ramanujanTheta (-q) (-q ^ 4) ^ 3 /
      ramanujanTheta (-q ^ 3) (-q ^ 12) +
    q ^ 2 * ramanujanTheta (-q ^ 3) (-q ^ 12) ^ 3

end RNotes.PartII.Chapter08.Entry_8_2_1


