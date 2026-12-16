-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:48.14701+00:00
-- url     : https://prove2.me/submissions/82ddc5a1-b344-4c38-b6a1-f5b07ff510e5

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_7a.hex_77.Def_RNotes_PartII_Chapter01_Entry_1_4_7
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_7`

Title: Shifted quadratic decomposition.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.7, p. 16, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_7.identity`. `Entry_1_4_7.identity` on ‖q‖<1 (all a): (-a*q;q)_infty/(-q;q)_infty * left = first + a*second with the node's series; standalone summability lemmas `leftSeries_summable`, `firstRightSeries_summable`, `secondRightSeries_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Exponent q^(n(n+1)) written as q^(n*(n+1)) in rnote also.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (a * q) q n * q ^ (n * (n + 1)) / qPoch (q ^ 2) (q ^ 2) n) ∧
      Summable (fun n : ℕ => qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
        (-q) ^ (n * (n + 1) / 2) / qPoch (-q) (-q) n) ∧
      Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
        q ^ (2 * n ^ 2 + 4 * n + 1) / qPoch (q ^ 4) (q ^ 4) n) ∧
      qPochInf (-(a * q)) q / qPochInf (-q) q *
          (∑' n : ℕ, qPoch (a * q) q n * q ^ (n * (n + 1)) / qPoch (q ^ 2) (q ^ 2) n) =
        (∑' n : ℕ, qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
            (-q) ^ (n * (n + 1) / 2) / qPoch (-q) (-q) n) +
          a * (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
            q ^ (2 * n ^ 2 + 4 * n + 1) / qPoch (q ^ 4) (q ^ 4) n) := by
  have htermL : (fun n : ℕ => qPoch (a * q) q n * q ^ (n * (n + 1)) /
      qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_7.leftTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_7.leftTerm
    rfl
  have htermF : (fun n : ℕ => qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
      (-q) ^ (n * (n + 1) / 2) / qPoch (-q) (-q) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_7.firstRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_7.firstRightTerm
    rw [RNotesQseries.triangular]
  have htermS : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
      q ^ (2 * n ^ 2 + 4 * n + 1) / qPoch (q ^ 4) (q ^ 4) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_7.secondRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_7.secondRightTerm
    rfl
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_7.sourceDomain q := hq
  have hsumL : Summable (fun n : ℕ => qPoch (a * q) q n * q ^ (n * (n + 1)) /
      qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_7.leftSeries_summable a q hsource
  have hsumF : Summable (fun n : ℕ => qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
      (-q) ^ (n * (n + 1) / 2) / qPoch (-q) (-q) n) := by
    rw [htermF]
    exact RNotes.PartII.Chapter01.Entry_1_4_7.firstRightSeries_summable a q hsource
  have hsumS : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
      q ^ (2 * n ^ 2 + 4 * n + 1) / qPoch (q ^ 4) (q ^ 4) n) := by
    rw [htermS]
    exact RNotes.PartII.Chapter01.Entry_1_4_7.secondRightSeries_summable a q hsource
  have hval : qPochInf (-(a * q)) q / qPochInf (-q) q *
        (∑' n : ℕ, qPoch (a * q) q n * q ^ (n * (n + 1)) / qPoch (q ^ 2) (q ^ 2) n) =
      (∑' n : ℕ, qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
          (-q) ^ (n * (n + 1) / 2) / qPoch (-q) (-q) n) +
        a * (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
          q ^ (2 * n ^ 2 + 4 * n + 1) / qPoch (q ^ 4) (q ^ 4) n) := by
    rw [htermL, htermF, htermS]
    rw [show (-(a * q) : ℂ) = -a * q by ring]
    change RNotes.PartII.Chapter01.Entry_1_4_7.statement a q
    exact RNotes.PartII.Chapter01.Entry_1_4_7.identity a q hsource
  exact ⟨hsumL, hsumF, hsumS, hval⟩
