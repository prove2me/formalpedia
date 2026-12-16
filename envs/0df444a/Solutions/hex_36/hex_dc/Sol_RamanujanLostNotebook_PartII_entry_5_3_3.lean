-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:31:33.349266+00:00
-- url     : https://prove2.me/submissions/9579502b-133a-4504-86d8-449c7479de93

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_ed.hex_0b.Def_RNotes_PartII_Chapter05_Entry_5_3_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_3`

Title: Squared odd Euler prefix and a theta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.3, p. 102.
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_3.identity`. rnote proves `Chapter05.Entry_5_3_3.identity` as the tsum equality sourceSeries = right-hand side on the source domain, and separately `sourceTerm_summable` for the left series, so the node's HasSum follows from summable.hasSum together with the identity. Summand (q;q^2)_n^2 q^(2n^2)/(q^2;q^2)_(2n) (rnote writes the square as a power, node as `qPoch q (q^2) n ^ 2`); right side ramanujanTheta(q,q^2)/psi(q).
Domain norm q < 1.
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch q (q ^ 2) n ^ 2 / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2))
      (ramanujanTheta q (q ^ 2) / thetaPsi q) := by
  have hterm : (fun n : ℕ => qPoch q (q ^ 2) n ^ 2 / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_3.sourceTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_3.sourceTerm
    rw [qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ =>
      qPoch q (q ^ 2) n ^ 2 / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_3.sourceTerm_summable q hq
  have hval : (∑' n : ℕ, qPoch q (q ^ 2) n ^ 2 / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2))
      = ramanujanTheta q (q ^ 2) / thetaPsi q := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_3.sourceSeries q =
      ramanujanTheta q (q ^ 2) / thetaPsi q
    rw [RNotes.PartII.Chapter05.Entry_5_3_3.identity q hq]
    rw [thetaPsi_eq_psi]
    rfl
  rw [← hval]
  exact hsum.hasSum
