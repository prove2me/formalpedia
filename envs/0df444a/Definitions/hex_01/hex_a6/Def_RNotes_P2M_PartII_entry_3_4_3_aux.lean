-- Prove2me | Definitions.hex_01.hex_a6.Def_RNotes_P2M_PartII_entry_3_4_3_aux
-- name    : RNotes_P2M_PartII_entry_3_4_3_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:38:33.614876+00:00
-- url     : https://prove2.me/theorems/01a6b310-1e4b-5f61-ab17-ba7316030e24
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_4_3_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_4_3_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_4_3_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_d2.hex_15.Def_RNotes_PartII_Chapter03_Entry_3_4_3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_4_3`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_4_3.statement_of_chapterDomain`; the four
summability obligations are the rnote lemmas `firstTerm_summable`,
`secondTerm_summable`, `lambertTwo_summable` and `lambertFour_summable`, up to
definitional equalities of the summands.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the first series of Entry 3.4.3. -/
lemma first_summable_343 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      ((((-1:ℂ)^n) * qPoch q (q^2) n) / qPoch (-q) q (2*n)) * q^(n^2)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_3.firstTerm_summable hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_3.firstTerm q =
      fun n : ℕ =>
        ((((-1:ℂ)^n) * qPoch q (q^2) n) / qPoch (-q) q (2*n)) * q^(n^2) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_3.firstTerm,
      qPoch_eq_finiteQPoch]
    ring
  rw [hfun] at h
  exact h

/-- Summability of the second series of Entry 3.4.3. -/
lemma second_summable_343 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (qPoch (-q) q (2*n+1) / qPoch q (q^2) (n+1)) * q^(n+1)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_3.secondTerm_summable hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_3.secondTerm q =
      fun n : ℕ =>
        (qPoch (-q) q (2*n+1) / qPoch q (q^2) (n+1)) * q^(n+1) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_3.secondTerm,
      qPoch_eq_finiteQPoch]
  rw [hfun] at h
  exact h

/-- Summability of the residue-class-2 Lambert series of Entry 3.4.3. -/
lemma lambert_two_summable_343 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(6*n+2) / (1 - q^(6*n+2))) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_3.lambertTwo_summable hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_3.lambertTerm q 2 =
      fun n : ℕ => q^(6*n+2) / (1 - q^(6*n+2)) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_3.lambertTerm]
  rw [hfun] at h
  exact h

/-- Summability of the residue-class-4 Lambert series of Entry 3.4.3. -/
lemma lambert_four_summable_343 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(6*n+4) / (1 - q^(6*n+4))) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_3.lambertFour_summable hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_3.lambertTerm q 4 =
      fun n : ℕ => q^(6*n+4) / (1 - q^(6*n+4)) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_3.lambertTerm]
  rw [hfun] at h
  exact h

/-- The Entry 3.4.3 identity. -/
lemma identity_343 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((((-1:ℂ)^n) * qPoch q (q^2) n) / qPoch (-q) q (2*n)) * q^(n^2)) +
      (2 : ℂ) * (∑' n : ℕ,
        (qPoch (-q) q (2*n+1) / qPoch q (q^2) (n+1)) * q^(n+1)) =
      (qPochInf (-q) (q^2) / thetaPhi (-(q^2))) *
        ((1 : ℂ) + 6 * (∑' n : ℕ, q^(6*n+2) / (1 - q^(6*n+2))) -
          6 * (∑' n : ℕ, q^(6*n+4) / (1 - q^(6*n+4)))) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_3.statement_of_chapterDomain hq
  have hfirst : (∑' n : ℕ,
        ((((-1:ℂ)^n) * qPoch q (q^2) n) / qPoch (-q) q (2*n)) * q^(n^2)) =
      RNotes.PartII.Chapter03.Entry_3_4_3.firstSeries q := by
    change (∑' n : ℕ,
        ((((-1:ℂ)^n) * qPoch q (q^2) n) / qPoch (-q) q (2*n)) * q^(n^2)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_3.firstTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_3.firstTerm,
      qPoch_eq_finiteQPoch]
    ring
  have hsecond : (∑' n : ℕ,
        (qPoch (-q) q (2*n+1) / qPoch q (q^2) (n+1)) * q^(n+1)) =
      RNotes.PartII.Chapter03.Entry_3_4_3.secondSeries q := by
    change (∑' n : ℕ,
        (qPoch (-q) q (2*n+1) / qPoch q (q^2) (n+1)) * q^(n+1)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_3.secondTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_3.secondTerm,
      qPoch_eq_finiteQPoch]
  have htwo : (∑' n : ℕ, q^(6*n+2) / (1 - q^(6*n+2))) =
      RNotes.PartII.Chapter03.Entry_3_4_3.lambertTwo q := by
    change (∑' n : ℕ, q^(6*n+2) / (1 - q^(6*n+2))) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_3.lambertTerm q 2 n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_3.lambertTerm]
  have hfour : (∑' n : ℕ, q^(6*n+4) / (1 - q^(6*n+4))) =
      RNotes.PartII.Chapter03.Entry_3_4_3.lambertFour q := by
    change (∑' n : ℕ, q^(6*n+4) / (1 - q^(6*n+4))) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_3.lambertTerm q 4 n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_3.lambertTerm]
  have hcoeff : RNotes.PartII.Chapter03.Entry_3_4_3.sourceCoefficient q =
      qPochInf (-q) (q^2) / thetaPhi (-(q^2)) := by
    rw [thetaPhi_eq_ramanujanTheta, qPochInf_eq_qPochhammerInfinity]
    rfl
  have hcomb : RNotes.PartII.Chapter03.Entry_3_4_3.lambertCombination q =
      (1 : ℂ) + 6 * (∑' n : ℕ, q^(6*n+2) / (1 - q^(6*n+2))) -
        6 * (∑' n : ℕ, q^(6*n+4) / (1 - q^(6*n+4))) := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_3.lambertCombination,
      ← htwo, ← hfour]
  rw [hfirst, hsecond, ← hcomb, ← hcoeff]
  exact h

end

end RamanujanLostNotebook.PartII


