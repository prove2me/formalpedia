-- Prove2me | Definitions.hex_dd.hex_d3.Def_RNotes_P2M_PartII_entry_3_6_2_aux
-- name    : RNotes_P2M_PartII_entry_3_6_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:24.295552+00:00
-- url     : https://prove2.me/theorems/ddd31d37-5329-565c-b631-d88a671d6a54
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_6_2_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_6_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_6_2_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_d6.hex_f2.Def_RNotes_PartII_Chapter03_Entry_3_6_2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_6_2`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_6_2.statement_proof`; the three summability
obligations are the rnote lemmas `leftTerm_summable`,
`firstRightTerm_summable` and `secondRightTerm_summable`, up to definitional
equalities of the summands (the second index shift uses `2(n+1)^2-(n+1) =
2n^2+3n+1`).
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the triangular series. -/
lemma left_summable_362 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(n*(n+1)/2) / qPoch (q^2) (q^2) n) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_2.leftTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_2.leftTerm q =
      fun n : ℕ => q^(n*(n+1)/2) / qPoch (q^2) (q^2) n := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_2.leftTerm, qPoch_eq_finiteQPoch]
    rw [RNotesQseries.triangular]
  rw [hfun] at h
  exact h

/-- Summability of the first right series. -/
lemma first_right_summable_362 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-q) (q^2) n * q^(n^2+n)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_2.firstRightTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_2.firstRightTerm q =
      fun n : ℕ => qPoch (-q) (q^2) n * q^(n^2+n) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_2.firstRightTerm,
      qPoch_eq_finiteQPoch]
  rw [hfun] at h
  exact h

/-- Summability of the second right series. -/
lemma second_right_summable_362 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(2*n^2+3*n+1) / qPoch (-q) (q^2) (n+1)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_2.secondRightTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_2.secondRightTerm q =
      fun n : ℕ => q^(2*n^2+3*n+1) / qPoch (-q) (q^2) (n+1) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_2.secondRightTerm,
      qPoch_eq_finiteQPoch]
    rw [show 2 * (n + 1) ^ 2 - (n + 1) = 2 * n ^ 2 + 3 * n + 1 by
      have h : 2 * (n + 1) ^ 2 = 2 * n ^ 2 + 4 * n + 2 := by ring
      omega]
  rw [hfun] at h
  exact h

/-- The Entry 3.6.2 identity. -/
lemma identity_362 (q : ℂ) (hq : ‖q‖ < 1) :
    (qPochInf (q^4) (q^4)) * (∑' n : ℕ, q^(n*(n+1)/2) / qPoch (q^2) (q^2) n) =
      (∑' n : ℕ, qPoch (-q) (q^2) n * q^(n^2+n)) +
        (∑' n : ℕ, q^(2*n^2+3*n+1) / qPoch (-q) (q^2) (n+1)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_2.statement_proof q hq
  have hleft : (∑' n : ℕ, q^(n*(n+1)/2) / qPoch (q^2) (q^2) n) =
      RNotes.PartII.Chapter03.Entry_3_6_2.leftSeries q := by
    change (∑' n : ℕ, q^(n*(n+1)/2) / qPoch (q^2) (q^2) n) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_6_2.leftTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_2.leftTerm, qPoch_eq_finiteQPoch]
    rw [RNotesQseries.triangular]
  have hfirst : (∑' n : ℕ, qPoch (-q) (q^2) n * q^(n^2+n)) =
      RNotes.PartII.Chapter03.Entry_3_6_2.firstRightSeries q := by
    change (∑' n : ℕ, qPoch (-q) (q^2) n * q^(n^2+n)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_6_2.firstRightTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_2.firstRightTerm,
      qPoch_eq_finiteQPoch]
  have hsecond : (∑' n : ℕ, q^(2*n^2+3*n+1) / qPoch (-q) (q^2) (n+1)) =
      RNotes.PartII.Chapter03.Entry_3_6_2.secondRightSeries q := by
    change (∑' n : ℕ, q^(2*n^2+3*n+1) / qPoch (-q) (q^2) (n+1)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_6_2.secondRightTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_2.secondRightTerm,
      qPoch_eq_finiteQPoch]
    rw [show 2 * (n + 1) ^ 2 - (n + 1) = 2 * n ^ 2 + 3 * n + 1 by
      have h : 2 * (n + 1) ^ 2 = 2 * n ^ 2 + 4 * n + 2 := by ring
      omega]
  rw [hleft, hfirst, hsecond, qPochInf_eq_qPochhammerInfinity]
  exact h

end

end RamanujanLostNotebook.PartII


