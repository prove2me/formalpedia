-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:31:22.607406+00:00
-- url     : https://prove2.me/submissions/c60ddd83-2b95-4098-b400-bcf06cbb2d43

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_39.hex_5b.Def_RNotes_PartII_Chapter05_Entry_5_3_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_2`

Title: Quadratic theta quotient with alternating psi.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.2, p. 101.
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_2.identity`. rnote proves `Chapter05.Entry_5_3_2.identity` as the tsum equality sourceSeries = right-hand side on the source domain, and separately `sourceTerm_summable` for the left series, so the node's HasSum follows from summable.hasSum together with the identity. Summand (-q;q^2)_n q^(n^2)/(q;q)_(2n); right side ramanujanTheta(q^2,q^4)/psi(-q), where rnote's `Chapter01.Entry_1_6_6.psi` is the sum of q^(n(n+1)/2)
over n >= 0, i.e. the node's thetaPsi. Domain norm q < 1.
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum (immediate combination).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (-q) (q ^ 2) n / qPoch q q (2 * n) * q ^ (n ^ 2))
      (ramanujanTheta (q ^ 2) (q ^ 4) / thetaPsi (-q)) := by
  have hterm : (fun n : ℕ => qPoch (-q) (q ^ 2) n / qPoch q q (2 * n) * q ^ (n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_2.sourceTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_2.sourceTerm
    rw [qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ => qPoch (-q) (q ^ 2) n / qPoch q q (2 * n) * q ^ (n ^ 2)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_2.sourceTerm_summable q hq
  have hval : (∑' n : ℕ, qPoch (-q) (q ^ 2) n / qPoch q q (2 * n) * q ^ (n ^ 2))
      = ramanujanTheta (q ^ 2) (q ^ 4) / thetaPsi (-q) := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_2.sourceSeries q =
      ramanujanTheta (q ^ 2) (q ^ 4) / thetaPsi (-q)
    rw [RNotes.PartII.Chapter05.Entry_5_3_2.identity q hq]
    rw [thetaPsi_eq_psi]
    rfl
  rw [← hval]
  exact hsum.hasSum
