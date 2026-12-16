-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_6_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:59:25.270965+00:00
-- url     : https://prove2.me/submissions/1d16db83-8013-43d8-a0e1-4fece2bbc34b

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_36.hex_e6.Def_RNotes_P2M_PartII_entry_3_6_6_aux
import Definitions.hex_ad.hex_5a.Def_RNotes_PartII_Chapter03_Entry_3_6_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_6_6`

Title: Theta quotient and a quadratic Pochhammer series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.6, p. 78, eq. (3.6.9).
Follows from: `RNotes.PartII.Chapter03.Entry_3_6_6.source_identity`. rnote proves leftSeries q = (1/2) * firstRightSeries q + (1/2) * (phi q ^ 2 / psi q) on norm q < 1; psi q is nonzero there (psi_ne_zero).
Difference: The node writes (thetaPhi q)^2 / (2 * thetaPsi q); rnote writes the factor 1/2 in front of the quotient; equal.
Difference: Summability is exported: leftTerm_summable and firstRightTerm_summable.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch (-q) (q ^ (2)) (n)) * (q ^ (n^2))) / (qPoch (-(q ^ (4))) (q ^ (4)) (n)))) ∧
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) * (q ^ (n^2))) / ((qPoch (-(q ^ (2))) (q ^ (2)) (n)) ^ (2)))) ∧
    (∑' n : ℕ, (((qPoch (-q) (q ^ (2)) (n)) * (q ^ (n^2))) / (qPoch (-(q ^ (4))) (q ^ (4)) (n)))) =
      (((∑' n : ℕ, (((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) * (q ^ (n^2))) / ((qPoch (-(q ^ (2))) (q ^ (2)) (n)) ^ (2)))) / (2 : ℂ)) + (((thetaPhi q) ^ (2)) / ((2 : ℂ) * (thetaPsi q)))) := by
  exact ⟨left_summable_366 q hq, first_right_summable_366 q hq, identity_366 q hq⟩
