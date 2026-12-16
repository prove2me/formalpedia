-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_6_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:58:55.417563+00:00
-- url     : https://prove2.me/submissions/517ab8a3-e0b7-4aa3-b0f1-3d8a8c049b42

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_dd.hex_d3.Def_RNotes_P2M_PartII_entry_3_6_2_aux
import Definitions.hex_d6.hex_f2.Def_RNotes_PartII_Chapter03_Entry_3_6_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_6_2`

Title: Companion parity decomposition with odd factors.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.2, p. 75, eq. (3.6.2).
Follows from: `RNotes.PartII.Chapter03.Entry_3_6_2.statement_proof`. rnote proves (q^4;q^4)_infinity times the triangular series equals the sum of the two right series on norm q < 1, and exports leftTerm_summable, firstRightTerm_summable and secondRightTerm_summable.
Difference: The node's exponent 2n^2+3n+1 for the shifted third series equals rnote's 2(n+1)^2-(n+1) (natural-number subtraction is harmless there).
Difference: Node's conjunction of summability and equality is split into separate theorems in rnote.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n*(n+1)/2)) / (qPoch (q ^ (2)) (q ^ (2)) (n)))) ∧
    Summable (fun n : ℕ => ((qPoch (-q) (q ^ (2)) (n)) * (q ^ (n^2+n)))) ∧
    Summable (fun n : ℕ => ((q ^ (2*n^2+3*n+1)) / (qPoch (-q) (q ^ (2)) (n+1)))) ∧
    ((qPochInf (q ^ (4)) (q ^ (4))) * (∑' n : ℕ, ((q ^ (n*(n+1)/2)) / (qPoch (q ^ (2)) (q ^ (2)) (n))))) =
      ((∑' n : ℕ, ((qPoch (-q) (q ^ (2)) (n)) * (q ^ (n^2+n)))) + (∑' n : ℕ, ((q ^ (2*n^2+3*n+1)) / (qPoch (-q) (q ^ (2)) (n+1))))) := by
  exact ⟨left_summable_362 q hq, first_right_summable_362 q hq,
    second_right_summable_362 q hq, identity_362 q hq⟩
