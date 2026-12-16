-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_3_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:28:21.163777+00:00
-- url     : https://prove2.me/submissions/6cdba4af-1c8f-4902-aaa5-1d1abf2b29ba

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_a7.hex_e6.Def_RNotes_PartII_Chapter05_Entry_5_3_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_3_5`

Title: Parameterized theta quotient with odd Euler denominator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.5, p. 103.
Follows from: `RNotes.PartII.Chapter05.Entry_5_3_5.identity`. rnote proves `Chapter05.Entry_5_3_5.identity` as the tsum equality sourceSeries = right-hand side on the source domain, and separately `sourceTerm_summable` for the left series, so the node's HasSum follows from summable.hasSum together with the identity. Summand (-aq;q^2)_n (-q/a;q^2)_n q^(n^2)/((q;q^2)_n (q^4;q^4)_n); right side ramanujanTheta(a q^2, q^2/a)/psi(-q). Domain a <> 0 and norm q < 1.
Difference: rnote states a tsum equality plus a separate summability theorem; the node packages them as one HasSum.
Difference: rnote writes the second numerator parameter as -(a^-1)*q where the node writes -q/a; they are equal in a field (not a syntactic match).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    HasSum (fun n : ℕ => qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2))
      (ramanujanTheta (a * q ^ 2) (q ^ 2 / a) / thetaPsi (-q)) := by
  have hterm : (fun n : ℕ => qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_3_5.sourceTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_3_5.sourceTerm
    simp only [qPoch_eq_finiteQPoch]
    ring
  have hsum : Summable (fun n : ℕ => qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter05.Entry_5_3_5.sourceTerm_summable a q ⟨ha, hq⟩
  have hval : (∑' n : ℕ, qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2))
      = ramanujanTheta (a * q ^ 2) (q ^ 2 / a) / thetaPsi (-q) := by
    rw [hterm]
    change RNotes.PartII.Chapter05.Entry_5_3_5.sourceSeries a q =
      ramanujanTheta (a * q ^ 2) (q ^ 2 / a) / thetaPsi (-q)
    rw [RNotes.PartII.Chapter05.Entry_5_3_5.identity a q ⟨ha, hq⟩]
    rw [thetaPsi_eq_psi]
    rfl
  rw [← hval]
  exact hsum.hasSum
