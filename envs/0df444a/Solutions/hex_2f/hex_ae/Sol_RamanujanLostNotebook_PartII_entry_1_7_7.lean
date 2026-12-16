-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:31:37.680117+00:00
-- url     : https://prove2.me/submissions/ed0f1746-4291-4558-9876-4b67da17e7f5

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_75.hex_b3.Def_RNotes_PartII_Chapter01_Entry_1_7_7
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_7`

Title: General theta from a shifted Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.7, p. 33, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_7.identity`. `Entry_1_7_7.identity`: leftSeries q = q * ramanujanTheta q (q^7) on ‖q‖<1; the platform `ramanujanTheta` is the same definition.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * (1 - q ^ (2 * n + 1)))) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        (qPoch q q n * (1 - q ^ (2 * n + 1)))) =
      q * ramanujanTheta q (q ^ 7) := by
  have hterm : (fun n : ℕ => (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * (1 - q ^ (2 * n + 1))))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_7.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_7_7.leftTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have hsum : Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * (1 - q ^ (2 * n + 1)))) := by
    have hdouble := RNotes.PartII.Chapter01.Entry_1_7_7.doubleTerm_summable q hq
    have hiter := hdouble.hasSum.prod_fiberwise fun n => (hdouble.prod_factor n).hasSum
    have hrows : Summable (fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_7.leftTerm q n) :=
      hiter.summable.congr fun n =>
        RNotes.PartII.Chapter01.Entry_1_7_7.row_eq_leftTerm q hq n
    rw [hterm]
    exact hrows
  have hval : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * (1 - q ^ (2 * n + 1)))) = q * ramanujanTheta q (q ^ 7) := by
    rw [hterm]
    change RNotes.PartII.Chapter01.Entry_1_7_7.leftSeries q = q * ramanujanTheta q (q ^ 7)
    rw [RNotes.PartII.Chapter01.Entry_1_7_7.identity q hq]
    rfl
  exact ⟨hsum, hval⟩
