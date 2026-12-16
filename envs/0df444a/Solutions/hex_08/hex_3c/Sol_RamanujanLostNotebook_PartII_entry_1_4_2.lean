-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:06.320041+00:00
-- url     : https://prove2.me/submissions/21920053-dbbe-4d5c-a911-a67429dba484

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_3b.hex_fe.Def_RNotes_PartII_Chapter01_Entry_1_4_2
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_2`

Title: Pair-product transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.2, p. 14, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_2.identity`. `Entry_1_4_2.identity` under `sourceDomain b q` (‖q‖<1, ‖b*q‖<1) and `DenominatorAdmissible a b q` gives (q;q^2)_infty (a*q;q^2)_infty * left = (-b*q;q)_infty * right with the node's series; summability `leftSeries_summable`, `rightSeries_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: rnote's admissibility has two parts: (a*q;q^2)_n ≠ 0 (node's ha) and (-b*q;q)_n ≠ 0, which follows from ‖b*q‖<1 and ‖q‖<1.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (hbq : ‖b * q‖ < 1)
    (ha : ∀ j : ℕ, a * q ^ (2 * j + 1) ≠ 1) :
    Summable (fun n : ℕ => qPoch (-q) q n * qPoch (-(b * q)) q n /
        qPoch (a * q) (q ^ 2) (n + 1) * q ^ n) ∧
      Summable (fun n : ℕ => qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n /
        qPoch (-(b * q)) q (2 * n + 1) * q ^ (2 * n)) ∧
      qPochInf q (q ^ 2) * qPochInf (a * q) (q ^ 2) *
          (∑' n : ℕ, qPoch (-q) q n * qPoch (-(b * q)) q n /
            qPoch (a * q) (q ^ 2) (n + 1) * q ^ n) =
        qPochInf (-(b * q)) q *
          (∑' n : ℕ, qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n /
            qPoch (-(b * q)) q (2 * n + 1) * q ^ (2 * n)) := by
  have hargB : (-(b * q) : ℂ) = -b * q := by ring
  have htermL : (fun n : ℕ => qPoch (-q) q n * qPoch (-(b * q)) q n /
      qPoch (a * q) (q ^ 2) (n + 1) * q ^ n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_2.leftTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_2.leftTerm
    rw [hargB]
  have htermR : (fun n : ℕ => qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n /
      qPoch (-(b * q)) q (2 * n + 1) * q ^ (2 * n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_2.rightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_2.rightTerm
    rw [hargB]
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_2.sourceDomain b q := ⟨hq, hbq⟩
  have hden : RNotes.PartII.Chapter01.Entry_1_4_2.DenominatorAdmissible a b q := by
    constructor
    · intro n
      apply RNotes.finiteQPoch_ne_zero_of_factors
      intro k
      rw [RNotes.qPochhammerFactor]
      apply sub_ne_zero.mpr
      intro h
      have hmul : (a * q) * (q ^ 2) ^ k = a * q ^ (2 * k + 1) := by
        rw [← pow_mul]
        ring
      rw [hmul] at h
      exact ha k h.symm
    · exact RNotes.PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        (-b * q) q (by simpa using hbq) hq
  have hsumL : Summable (fun n : ℕ => qPoch (-q) q n * qPoch (-(b * q)) q n /
      qPoch (a * q) (q ^ 2) (n + 1) * q ^ n) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_2.leftSeries_summable a b q hsource hden
  have hsumR : Summable (fun n : ℕ => qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n /
      qPoch (-(b * q)) q (2 * n + 1) * q ^ (2 * n)) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_4_2.rightSeries_summable a b q hsource hden
  have hval : qPochInf q (q ^ 2) * qPochInf (a * q) (q ^ 2) *
        (∑' n : ℕ, qPoch (-q) q n * qPoch (-(b * q)) q n /
          qPoch (a * q) (q ^ 2) (n + 1) * q ^ n) =
      qPochInf (-(b * q)) q *
        (∑' n : ℕ, qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n /
          qPoch (-(b * q)) q (2 * n + 1) * q ^ (2 * n)) := by
    rw [htermL, htermR, hargB]
    change RNotes.PartII.Chapter01.Entry_1_4_2.statement a b q
    exact RNotes.PartII.Chapter01.Entry_1_4_2.identity a b q hsource hden
  exact ⟨hsumL, hsumR, hval⟩
