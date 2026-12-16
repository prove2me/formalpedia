-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:59:48.260074+00:00
-- url     : https://prove2.me/submissions/c91c8ce1-e144-4e61-81e4-c9bbdf0fe3b7

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_cc.hex_cc.Def_RNotes_PartII_Chapter04_Entry_4_2_11
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_11`

Title: General theta over psi.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.11, p. 87.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_11.identity`. rnote proves f(q,q^5)/psi(q) = sum (-1)^n (q;q^2)_n q^(n(n+2))/(q^4;q^4)_n for ‖q‖<1 (f is ramanujanTheta), with psi q <> 0 (`Entry_4_2_11.psi_ne_zero`). Summand identical. Summability: `Entry_4_2_11.Watson.sourceInfiniteTerm_summable` (module Entry_4_2_11_WatsonLimit).
Difference: rnote states tsum equality; node states HasSum.
Difference: rnote's psi q is the sum of q^(RNotesQseries.triangular n) (equal to n(n+1)/2), and rnote's ramanujanTheta (RNotes.ramanujanTheta, Foundation) uses the same Int.toNat exponent form as the platform.
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi q ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n)
      (ramanujanTheta q (q ^ 5) / thetaPsi q) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hpsi : thetaPsi q = RNotes.PartII.Chapter01.Entry_1_6_6.psi q := by
    rfl
  have htheta : ramanujanTheta q (q ^ 5) = RNotes.ramanujanTheta q (q ^ 5) := by
    rfl
  have hne : thetaPsi q ≠ 0 := by
    rw [hpsi]
    exact RNotes.PartII.Chapter04.Entry_4_2_11.psi_ne_zero q hq
  have hsum : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_11.rightTerm q n) := by
    convert RNotes.PartII.Chapter04.Entry_4_2_11.Watson.sourceInfiniteTerm_summable q hq using 1
    ext n
    exact (RNotes.PartII.Chapter04.Entry_4_2_11.sourceInfiniteTerm_eq_rightTerm q n).symm
  have hid := RNotes.PartII.Chapter04.Entry_4_2_11.identity q hq
  refine ⟨hne, ?_⟩
  have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_11.rightTerm q n)
      (RNotes.PartII.Chapter04.Entry_4_2_11.rightSeries q) := hsum.hasSum
  convert hhas using 1
  · ext n
    simp only [RNotes.PartII.Chapter04.Entry_4_2_11.rightTerm, qPoch, RNotes.Upstream.finiteQPoch,
      hqPoch_prod]
  · rw [← hid, htheta, hpsi]
