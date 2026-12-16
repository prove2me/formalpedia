-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_4_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:56:33.592433+00:00
-- url     : https://prove2.me/submissions/e624ec60-5149-44c9-b56b-e2f2a9da02f1

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_01.hex_a6.Def_RNotes_P2M_PartII_entry_3_4_3_aux
import Definitions.hex_d2.hex_15.Def_RNotes_PartII_Chapter03_Entry_3_4_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_4_3`

Title: Derivative limit of the even companion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.3, p. 64, eq. (3.4.6).
Follows from: `RNotes.PartII.Chapter03.Entry_3_4_3.statement_of_chapterDomain`. rnote proves the identity on norm q < 1 and exports all four series summability lemmas (firstTerm_summable, secondTerm_summable, lambertTwo_summable, lambertFour_summable).
Difference: The coefficient sourceCoefficient equals the reciprocal Euler product (sourceCoefficient_eq_euler_inv).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) / (qPoch (-q) q (2*n))) * (q ^ (n^2)))) ∧
    Summable (fun n : ℕ => (((qPoch (-q) q (2*n+1)) / (qPoch q (q ^ (2)) (n+1))) * (q ^ (n+1)))) ∧
    Summable (fun n : ℕ => ((q ^ (6*n+2)) / ((1 : ℂ) - (q ^ (6*n+2))))) ∧
    Summable (fun n : ℕ => ((q ^ (6*n+4)) / ((1 : ℂ) - (q ^ (6*n+4))))) ∧
    ((∑' n : ℕ, (((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) / (qPoch (-q) q (2*n))) * (q ^ (n^2)))) + ((2 : ℂ) * (∑' n : ℕ, (((qPoch (-q) q (2*n+1)) / (qPoch q (q ^ (2)) (n+1))) * (q ^ (n+1)))))) =
      (((qPochInf (-q) (q ^ (2))) / (thetaPhi (-(q ^ (2))))) * (((1 : ℂ) + ((6 : ℂ) * (∑' n : ℕ, ((q ^ (6*n+2)) / ((1 : ℂ) - (q ^ (6*n+2))))))) - ((6 : ℂ) * (∑' n : ℕ, ((q ^ (6*n+4)) / ((1 : ℂ) - (q ^ (6*n+4)))))))) := by
  exact ⟨first_summable_343 q hq, second_summable_343 q hq,
    lambert_two_summable_343 q hq, lambert_four_summable_343 q hq,
    identity_343 q hq⟩
