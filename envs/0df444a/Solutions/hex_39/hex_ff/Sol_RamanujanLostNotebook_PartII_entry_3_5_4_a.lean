-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_5_4_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:57:29.893179+00:00
-- url     : https://prove2.me/submissions/ea843317-fca8-4715-9d09-106f7f1bd18e

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_17.hex_f8.Def_RNotes_P2M_PartII_entry_3_5_4_a_aux
import Definitions.hex_9f.hex_b5.Def_RNotes_PartII_Chapter03_Entry_3_5_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_5_4_a`

Title: Modulus-seven theta representation 4a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.4, p. 71, eq. (3.5.13).
Follows from: `RNotes.PartII.Chapter03.Entry_3_5_4.firstStatement_proof`. rnote proves the first statement on norm q < 1.
Difference: Summability of the source terms is not exported; specializedDoubleTerm_summable concerns the double series, not the single source series.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ (n^2))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ (n^2))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n))))) =
      (((ramanujanTheta (q ^ (10)) (q ^ (11))) - ((q ^ (1)) * (ramanujanTheta (q ^ (4)) (q ^ (17))))) / (qPochInf (q ^ (2)) (q ^ (2)))) := by
  exact ⟨source_summable_354 q hq, by simpa using identity_354 q hq⟩
