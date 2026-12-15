-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_5_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:55.818794+00:00
-- url     : https://prove2.me/submissions/5903ab98-ef4c-40f8-a99c-32b8a6330fd3

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_89.hex_3e.Def_RNotes_P2M_PartII_entry_3_5_2_aux
import Definitions.hex_b1.hex_fd.Def_RNotes_PartII_Chapter03_Entry_3_5_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_5_2`

Title: Second Rogers–Ramanujan quintuple specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.2, p. 68, eq. (3.5.3).
Follows from: `RNotes.PartII.Chapter03.Entry_3_5_2.statement_of_chapterDomain`. rnote proves the identity on norm q < 1.
Difference: Same summability situation as entry_3_5_1: not exported, derivable from the Foundation theta summability lemma.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n^2+n)) / (qPoch q q (n)))) ∧
    Summable (fun z : ℤ => (((-1 : ℂ) ^ (z)) * ((q ^ (15*z^2+4*z)) + (q ^ (15*z^2+14*z+3))))) ∧
    ((qPochInf (q ^ (2)) (q ^ (2))) * (∑' n : ℕ, ((q ^ (n^2+n)) / (qPoch q q (n))))) =
      (∑' z : ℤ, (((-1 : ℂ) ^ (z)) * ((q ^ (15*z^2+4*z)) + (q ^ (15*z^2+14*z+3))))) := by
  exact ⟨left_summable_352 q hq, right_summable_352 q hq, entry_3_5_2_eq q hq⟩
