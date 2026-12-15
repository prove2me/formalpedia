-- Prove2me | Definitions.hex_66.hex_6b.Def_RNotes_P2M_PartII_entry_3_6_4_aux
-- name    : RNotes_P2M_PartII_entry_3_6_4_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:32:43.374227+00:00
-- url     : https://prove2.me/theorems/666bb516-2391-5dd2-a140-c7b4c761ae06
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_6_4_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_6_4_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_6_4_aux of the rnote repository at acdddf1a.

import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_56.hex_d9.Def_RNotes_PartII_Chapter03_Entry_3_6_4
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_6_4`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_6_4.literalIdentity`, translated through the
identifications `thetaPhi = ramanujanTheta` and `thetaPsi = psi`.  The two
summability obligations are the rnote lemmas `literalFirstTerm_summable` and
`secondTerm_summable`, up to definitional equality of the summands.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the bilateral Lambert series. -/
lemma first_summable_364 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (fun z : ℤ => q^(z^2+z) / (1 + q^(2*z))) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_4.literalFirstTerm_summable q hq hq0
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_4.literalFirstTerm q =
      fun z : ℤ => q^(z^2+z) / (1 + q^(2*z)) := by
    funext z
    simp [RNotes.PartII.Chapter03.Entry_3_6_4.literalFirstTerm]
  rw [hfun] at h
  exact h

/-- Summability of the unilateral Lambert series. -/
lemma second_summable_364 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^((n+1)^2) / (1 + q^(2*n+1))) := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_4.secondTerm_summable q hq
  have hfun : RNotes.PartII.Chapter03.Entry_3_6_4.secondTerm q =
      fun n : ℕ => q^((n+1)^2) / (1 + q^(2*n+1)) := by
    funext n
    simp [RNotes.PartII.Chapter03.Entry_3_6_4.secondTerm]
  rw [hfun] at h
  exact h

/-- The Entry 3.6.4 identity. -/
lemma identity_364 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (thetaPhi q * 2) * (∑' z : ℤ, q^(z^2+z) / (1 + q^(2*z))) -
      (8 * thetaPsi (q^2)) * (∑' n : ℕ, q^((n+1)^2) / (1 + q^(2*n+1))) =
    thetaPhi (-q)^3 := by
  have h := RNotes.PartII.Chapter03.Entry_3_6_4.literalIdentity q hq hq0
  unfold RNotes.PartII.Chapter03.Entry_3_6_4.literalStatement at h
  have hphi : thetaPhi q = RNotes.PartII.Chapter03.Entry_3_6_4.phi q := by
    rw [thetaPhi_eq_ramanujanTheta]; rfl
  have hpsi : thetaPsi (q^2) = RNotes.PartII.Chapter03.Entry_3_6_4.psi (q^2) := by
    rw [thetaPsi_eq_psi]; rfl
  have hphi' : thetaPhi (-q) = RNotes.PartII.Chapter03.Entry_3_6_4.phi (-q) := by
    rw [thetaPhi_eq_ramanujanTheta]; rfl
  have hS1 : (∑' z : ℤ, q^(z^2+z) / (1 + q^(2*z))) =
      RNotes.PartII.Chapter03.Entry_3_6_4.literalFirstSeries q := rfl
  have hS2 : (∑' n : ℕ, q^((n+1)^2) / (1 + q^(2*n+1))) =
      RNotes.PartII.Chapter03.Entry_3_6_4.secondSeries q := rfl
  rw [hphi, hpsi, hphi', hS1, hS2]
  convert h using 1 <;> ring

end

end RamanujanLostNotebook.PartII


