-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:14.102902+00:00
-- url     : https://prove2.me/submissions/7b310ff3-e91b-41ce-a3d2-0c17760f449c

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_3`

Title: Linear series and a quadratic companion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.3, p. 14, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_3.regularLocus`. `Entry_1_4_3.regularLocus` states left = right/((a*q;q)_infty (b*q;q^2)_infty) under ‖q‖<1, ‖a*q‖<1, ‖b‖<1, exactly the node's hypotheses; summability `leftSeries_summable`, `rightSeries_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: rnote's left summand is (a*q)^n/..., node's is a^n*q^n/...: equal by mul_pow.
Difference: Node writes 1/(P) * R, rnote R/P.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) (hb : ‖b‖ < 1) :
    Summable (fun n : ℕ => a ^ n * q ^ n / (qPoch q q n * qPoch (b * q) (q ^ 2) n)) ∧
      Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * b ^ n * q ^ (n ^ 2) /
        qPoch (q ^ 2) (q ^ 2) n) ∧
      (∑' n : ℕ, a ^ n * q ^ n / (qPoch q q n * qPoch (b * q) (q ^ 2) n)) =
        1 / (qPochInf (a * q) q * qPochInf (b * q) (q ^ 2)) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * b ^ n * q ^ (n ^ 2) /
            qPoch (q ^ 2) (q ^ 2) n) := by
  have htermL : (fun n : ℕ => a ^ n * q ^ n /
      (qPoch q q n * qPoch (b * q) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_3.leftTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_3.leftTerm
    rw [mul_pow]
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * b ^ n *
      q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_3.rightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_3.rightTerm
    rfl
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_3.sourceDomain a b q :=
    ⟨hq, haq, hb⟩
  have hsumL : Summable (fun n : ℕ => a ^ n * q ^ n /
      (qPoch q q n * qPoch (b * q) (q ^ 2) n)) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_3.leftSeries_summable a b q hsource
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * b ^ n *
      q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_4_3.rightSeries_summable a b q hsource
  have hval : (∑' n : ℕ, a ^ n * q ^ n /
      (qPoch q q n * qPoch (b * q) (q ^ 2) n)) =
        1 / (qPochInf (a * q) q * qPochInf (b * q) (q ^ 2)) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * b ^ n *
            q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_4_3.leftSeries a b q =
      1 / (RNotes.qPochhammerInfinity (a * q) q *
        RNotes.qPochhammerInfinity (b * q) (q ^ 2)) *
          RNotes.PartII.Chapter01.Entry_1_4_3.rightSeries a b q
    rw [RNotes.PartII.Chapter01.Entry_1_4_3.regularLocus a b q hsource]
    rw [div_eq_mul_inv]
    ring
  exact ⟨hsumL, hsumR, hval⟩
