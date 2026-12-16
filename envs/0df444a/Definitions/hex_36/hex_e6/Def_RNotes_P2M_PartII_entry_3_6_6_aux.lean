-- Prove2me | Definitions.hex_36.hex_e6.Def_RNotes_P2M_PartII_entry_3_6_6_aux
-- name    : RNotes_P2M_PartII_entry_3_6_6_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:53:30.685888+00:00
-- url     : https://prove2.me/theorems/36e6af1d-e576-54b4-8860-6cc5c03f79e9
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_6_6_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_6_6_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_6_6_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_ad.hex_5a.Def_RNotes_PartII_Chapter03_Entry_3_6_6
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_6_6`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_6_6.source_identity`, translated through the
identifications `thetaPhi = ramanujanTheta` and `thetaPsi = psi`; the two
summability obligations are the rnote lemmas `leftTerm_summable` and
`firstRightTerm_summable`.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the left series. -/
lemma left_summable_366 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-q) (q^2) n * q^(n^2) /
      qPoch (-(q^4)) (q^4) n) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_6.leftTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_6.leftTerm q =
      fun n : ℕ => qPoch (-q) (q^2) n * q^(n^2) / qPoch (-(q^4)) (q^4) n := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_6.leftTerm, qPoch_eq_finiteQPoch]
  rw [hfun] at h
  exact h

/-- Summability of the first right series. -/
lemma first_right_summable_366 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2) /
      (qPoch (-(q^2)) (q^2) n)^2) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_6.firstRightTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_6.firstRightTerm q =
      fun n : ℕ => (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2) /
        (qPoch (-(q^2)) (q^2) n)^2 := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_6.firstRightTerm,
      qPoch_eq_finiteQPoch]
  rw [hfun] at h
  exact h

/-- The Entry 3.6.6 identity. -/
lemma identity_366 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, qPoch (-q) (q^2) n * q^(n^2) / qPoch (-(q^4)) (q^4) n) =
      (∑' n : ℕ, (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2) /
        (qPoch (-(q^2)) (q^2) n)^2) / 2 +
        (thetaPhi q)^2 / (2 * thetaPsi q) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_6.source_identity q hq
  have hleft : (∑' n : ℕ, qPoch (-q) (q^2) n * q^(n^2) /
        qPoch (-(q^4)) (q^4) n) =
      RNotes.PartII.Chapter03.Entry_3_6_6.leftSeries q := by
    change (∑' n : ℕ, qPoch (-q) (q^2) n * q^(n^2) /
        qPoch (-(q^4)) (q^4) n) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_6_6.leftTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_6.leftTerm, qPoch_eq_finiteQPoch]
  have hright : (∑' n : ℕ, (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2) /
        (qPoch (-(q^2)) (q^2) n)^2) =
      RNotes.PartII.Chapter03.Entry_3_6_6.firstRightSeries q := by
    change (∑' n : ℕ, (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2) /
        (qPoch (-(q^2)) (q^2) n)^2) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_6_6.firstRightTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_6_6.firstRightTerm,
      qPoch_eq_finiteQPoch]
  have hphi : thetaPhi q = RNotes.PartII.Chapter03.Entry_3_6_4.phi q := by
    rw [thetaPhi_eq_ramanujanTheta]; rfl
  have hpsi : thetaPsi q = RNotes.PartII.Chapter01.Entry_1_6_6.psi q := by
    rw [thetaPsi_eq_psi]
  rw [hleft, hright, hphi, hpsi]
  rw [h]
  rw [RNotes.PartII.Chapter03.Entry_3_6_6.sourceRhs]
  ring

end

end RamanujanLostNotebook.PartII


