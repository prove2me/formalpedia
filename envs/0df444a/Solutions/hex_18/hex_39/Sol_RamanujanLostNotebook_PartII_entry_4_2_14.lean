-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_14
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:27:59.309918+00:00
-- url     : https://prove2.me/submissions/74a34288-d905-421b-8a41-db3a8cb96f82

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_0b.hex_5e.Def_RNotes_PartII_Chapter04_Entry_4_2_14
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_14`

Title: Signed theta sum over psi.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.14, p. 88.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_14.identity`. rnote proves (1/psi(q)) * sum (-1)^n q^(3n^2+2n)(1+q^(2n+1)) = sum (-1)^n (q;q^2)_n q^(n(n+2))/(q^2;q^2)_n^2 for ‖q‖<1 with psi q <> 0 (`Entry_4_2_14.psi_ne_zero`). The left series and summand are identical to the node's. Summability of the theta-like series: `Entry_4_2_14.Watson.thetaInfiniteTerm_summable` with `thetaInfiniteTerm_eq_leftTerm`; of the right series:
`Entry_4_2_14.Watson.sourceInfiniteTerm_summable`.
Difference: rnote states tsum equality `(1 / psi q) * leftSeries q = rightSeries q`; node packages a Summable conjunct for the left series and HasSum for the right.
Difference: rnote's psi q is the sum of q^(RNotesQseries.triangular n) (equal to n(n+1)/2), and rnote's ramanujanTheta (RNotes.ramanujanTheta, Foundation) uses the same Int.toNat exponent form as the platform.
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1))) ∧
    thetaPsi q ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n * (n + 2)) / (qPoch (q ^ 2) (q ^ 2) n) ^ 2)
      ((1 / thetaPsi q) * (∑' n : ℕ,
        (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1)))) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hpsi : thetaPsi q = RNotes.PartII.Chapter01.Entry_1_6_6.psi q := by
    rfl
  have hleft : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_14.leftTerm q n) := by
    convert RNotes.PartII.Chapter04.Entry_4_2_14.Watson.thetaInfiniteTerm_summable q hq using 1
    ext n
    exact (RNotes.PartII.Chapter04.Entry_4_2_14.thetaInfiniteTerm_eq_leftTerm q n).symm
  have hne : thetaPsi q ≠ 0 := by
    rw [hpsi]
    exact RNotes.PartII.Chapter04.Entry_4_2_14.psi_ne_zero q hq
  have hright : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_14.rightTerm q n) := by
    convert RNotes.PartII.Chapter04.Entry_4_2_14.Watson.sourceInfiniteTerm_summable q hq using 1
    ext n
    exact (RNotes.PartII.Chapter04.Entry_4_2_14.sourceInfiniteTerm_eq_rightTerm q n).symm
  have hid := RNotes.PartII.Chapter04.Entry_4_2_14.identity q hq
  refine ⟨?_, hne, ?_⟩
  · simpa only [RNotes.PartII.Chapter04.Entry_4_2_14.leftTerm] using hleft
  · have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_14.rightTerm q n)
        (RNotes.PartII.Chapter04.Entry_4_2_14.rightSeries q) := hright.hasSum
    convert hhas using 1
    · ext n
      simp only [RNotes.PartII.Chapter04.Entry_4_2_14.rightTerm, qPoch, RNotes.Upstream.finiteQPoch,
        hqPoch_prod]
    · rw [← hid, hpsi]
      simp only [RNotes.PartII.Chapter04.Entry_4_2_14.leftSeries,
        RNotes.PartII.Chapter04.Entry_4_2_14.leftTerm]
