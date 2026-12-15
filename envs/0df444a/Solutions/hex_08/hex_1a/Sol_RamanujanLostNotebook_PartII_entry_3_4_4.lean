-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_4_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:42.522821+00:00
-- url     : https://prove2.me/submissions/c998c774-c2f3-4785-bf9c-a62672f45798

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_d9.hex_39.Def_RNotes_P2M_PartII_entry_3_4_4_aux
import Definitions.hex_56.hex_e3.Def_RNotes_PartII_Chapter03_Entry_3_4_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_4_4`

Title: Odd companion at a equal to one.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.4, p. 65, eq. (3.4.7).
Follows from: `RNotes.PartII.Chapter03.Entry_3_4_4.statement_of_chapterDomain`. rnote proves the identity on norm q < 1; psi is thetaPsi.
Difference: Summability of the series term is not exported; it follows from Entry_3_4_2.firstTerm_summable at a = 1 through term_eq_entry342_firstTerm.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch (-q) (q ^ (2)) (n)) / (qPoch q q (2*n+1))) * (q ^ ((n+1)^2)))) ∧
    (∑' n : ℕ, (((qPoch (-q) (q ^ (2)) (n)) / (qPoch q q (2*n+1))) * (q ^ ((n+1)^2)))) =
      ((q * (thetaPsi (q ^ (6)))) / (thetaPsi (-q))) := by
  exact ⟨term_summable_344 q hq, entry_3_4_4_eq q hq⟩
