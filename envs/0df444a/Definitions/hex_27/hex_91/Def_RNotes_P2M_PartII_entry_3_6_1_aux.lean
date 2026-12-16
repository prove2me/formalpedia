-- Prove2me | Definitions.hex_27.hex_91.Def_RNotes_P2M_PartII_entry_3_6_1_aux
-- name    : RNotes_P2M_PartII_entry_3_6_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:13.111111+00:00
-- url     : https://prove2.me/theorems/279119e4-0db9-5e82-a070-5a363f974a3b
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_6_1_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_6_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_6_1_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_08.hex_a9.Def_RNotes_PartII_Chapter03_Entry_3_6_1
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_6_1`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_6_1.statement_proof`; the three summability
obligations are the rnote lemmas `leftTerm_summable`,
`firstRightTerm_summable` and `secondRightTerm_summable`, up to definitional
equalities of the summands.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the triangular series. -/
lemma left_summable_361 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(n*(n+1)/2) / qPoch (q^2) (q^2) n) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_1.leftTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_1.leftTerm q =
      fun n : ℕ => q^(n*(n+1)/2) / qPoch (q^2) (q^2) n := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_1.leftTerm, qPoch_eq_finiteQPoch]
    rw [RNotesQseries.triangular]
  rw [hfun] at h
  exact h

/-- Summability of the first right series. -/
lemma first_right_summable_361 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(2*n^2+n) / qPoch (-(q^2)) (q^2) n) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_1.firstRightTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_1.firstRightTerm q =
      fun n : ℕ => q^(2*n^2+n) / qPoch (-(q^2)) (q^2) n := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_1.firstRightTerm,
      qPoch_eq_finiteQPoch]
  rw [hfun] at h
  exact h

/-- Summability of the second right series. -/
lemma second_right_summable_361 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-1:ℂ) (q^2) (n+1) * q^((n+1)^2)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_1.secondRightTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_1.secondRightTerm q =
      fun n : ℕ => qPoch (-1:ℂ) (q^2) (n+1) * q^((n+1)^2) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_1.secondRightTerm,
      qPoch_eq_finiteQPoch]
  rw [hfun] at h
  exact h

/-- The Entry 3.6.1 identity. -/
lemma identity_361 (q : ℂ) (hq : ‖q‖ < 1) :
    (qPochInf (-q) (-q)) * (∑' n : ℕ, q^(n*(n+1)/2) / qPoch (q^2) (q^2) n) =
      (∑' n : ℕ, q^(2*n^2+n) / qPoch (-(q^2)) (q^2) n) +
        (∑' n : ℕ, qPoch (-1:ℂ) (q^2) (n+1) * q^((n+1)^2)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_1.statement_proof q hq
  have hleft : (∑' n : ℕ, q^(n*(n+1)/2) / qPoch (q^2) (q^2) n) =
      RNotes.PartII.Chapter03.Entry_3_6_1.leftSeries q := by
    change (∑' n : ℕ, q^(n*(n+1)/2) / qPoch (q^2) (q^2) n) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_6_1.leftTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_1.leftTerm, qPoch_eq_finiteQPoch]
    rw [RNotesQseries.triangular]
  have hfirst : (∑' n : ℕ, q^(2*n^2+n) / qPoch (-(q^2)) (q^2) n) =
      RNotes.PartII.Chapter03.Entry_3_6_1.firstRightSeries q := by
    change (∑' n : ℕ, q^(2*n^2+n) / qPoch (-(q^2)) (q^2) n) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_6_1.firstRightTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_1.firstRightTerm,
      qPoch_eq_finiteQPoch]
  have hsecond : (∑' n : ℕ, qPoch (-1:ℂ) (q^2) (n+1) * q^((n+1)^2)) =
      RNotes.PartII.Chapter03.Entry_3_6_1.secondRightSeries q := by
    change (∑' n : ℕ, qPoch (-1:ℂ) (q^2) (n+1) * q^((n+1)^2)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_6_1.secondRightTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_1.secondRightTerm,
      qPoch_eq_finiteQPoch]
  rw [hleft, hfirst, hsecond, qPochInf_eq_qPochhammerInfinity]
  exact h

end

end RamanujanLostNotebook.PartII


