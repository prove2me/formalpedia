-- Prove2me | Definitions.hex_8f.hex_a0.Def_RNotes_P2M_PartII_entry_3_4_7_aux
-- name    : RNotes_P2M_PartII_entry_3_4_7_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:46:23.93546+00:00
-- url     : https://prove2.me/theorems/8fa08fde-13fe-59c1-ad46-8baefb8988f4
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_4_7_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_4_7_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_4_7_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_c4.hex_00.Def_RNotes_PartII_Chapter03_Entry_3_4_7_SemiFinite
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_4_7`.

The node's identity is `RNotes.PartII.Chapter03.Entry_3_4_7.statement` (the
conclusion of `regularLocusIdentity` on `printedDomain` and
`DenominatorAdmissible`); the node's four series are the rnote series with the
platform `qPoch`/`qPochInf` in place of `finiteQPoch`/`qPochhammerInfinity`,
and with the factor `1/a` of the negative Lambert half pulled out of the sum
(`node fourth summand = a * secondLambertTerm`).
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The `DenominatorAdmissible` hypothesis of Entry 3.4.7 from the node's
hypotheses. -/
lemma denominatorAdmissible_347 (q a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-1 / a) q (n + 1) ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q ^ n ≠ 0 ∧ 1 + q ^ (n + 1) / a ≠ 0)
    (hbfin : ∀ n : ℕ, qPoch (-q / b) q n ≠ 0)
    (hbinf : qPochInf (-q / b) q ≠ 0) :
    RNotes.PartII.Chapter03.Entry_3_4_7.DenominatorAdmissible a b q := by
  have hfin' : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-1 / a) q (n + 1) ≠ 0 := by
    intro n
    rw [← qPoch_eq_finiteQPoch]
    exact hfin n
  have hbfin' : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-q / b) q n ≠ 0 := by
    intro n
    rw [← qPoch_eq_finiteQPoch]
    exact hbfin n
  have hbinf' : RNotes.qPochhammerInfinity (-q / b) q ≠ 0 := by
    rw [← qPochInf_eq_qPochhammerInfinity]
    exact hbinf
  exact ⟨hfin', hbfin', fun n => (hlin n).1, fun n => (hlin n).2, hbinf'⟩

/-- Summability of the first source series of Entry 3.4.7. -/
lemma first_summable_347 (q a b : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-1 / a) q (n + 1) ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q ^ n ≠ 0 ∧ 1 + q ^ (n + 1) / a ≠ 0)
    (hb : b ≠ 0) (hbfin : ∀ n : ℕ, qPoch (-q / b) q n ≠ 0)
    (hbinf : qPochInf (-q / b) q ≠ 0) :
    Summable (fun n : ℕ => q ^ (n^2) /
      (((a ^ (n+1)) * (b ^ n)) * (qPoch (-1 / a) q (n+1)) * (qPoch (-q / b) q n))) := by
  have hden := denominatorAdmissible_347 q a b ha hb hfin hlin hbfin hbinf
  have h := RNotes.PartII.Chapter03.Entry_3_4_7.firstTerm_summable
    (a := a) (b := b) (q := q) ⟨hq, ha, hb⟩ hden
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_7.firstTerm a b q =
      fun n : ℕ => q ^ (n^2) /
        (((a ^ (n+1)) * (b ^ n)) * (qPoch (-1 / a) q (n+1)) * (qPoch (-q / b) q n)) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.firstTerm, qPoch_eq_finiteQPoch]
    have han : a ^ (n+1) ≠ 0 := pow_ne_zero _ ha
    have hbn : b ^ n ≠ 0 := pow_ne_zero _ hb
    rw [inv_pow, inv_pow]
    field_simp [han, hbn]
    try ring
  have h' : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter03.Entry_3_4_7.firstTerm a b q n) := h
  rw [hfun] at h'
  exact h'

/-- Summability of the second source series of Entry 3.4.7. -/
lemma second_summable_347 (q a b : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    Summable (fun n : ℕ => qPoch ((-a) * q) q n * qPoch (-b) q (n+1) * q ^ (n+1)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_7.secondTerm_summable
    (a := a) (b := b) (q := q) ⟨hq, ha, hb⟩
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_7.secondTerm a b q =
      fun n : ℕ => qPoch ((-a) * q) q n * qPoch (-b) q (n+1) * q ^ (n+1) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.secondTerm, qPoch_eq_finiteQPoch]
  have h' : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter03.Entry_3_4_7.secondTerm a b q n) := h
  rw [hfun] at h'
  exact h'

/-- Summability of the nonnegative Lambert half of Entry 3.4.7. -/
lemma firstLambert_summable_347 (q a b : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    Summable (fun n : ℕ => b ^ n * q ^ (n*(n+1)/2) / (1 + a * q^n)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm_summable
    (a := a) (b := b) (q := q) ⟨hq, ha, hb⟩
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm a b q =
      fun n : ℕ => b ^ n * q ^ (n*(n+1)/2) / (1 + a * q^n) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm]
    have htri : RNotesQseries.triangular n = n*(n+1)/2 := by
      have hh := RNotesQseries.two_mul_triangular n
      omega
    rw [htri]
  have h' : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm a b q n) := h
  rw [hfun] at h'
  exact h'

/-- Summability of the negative Lambert half of Entry 3.4.7. -/
lemma secondLambert_summable_347 (q a b : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    Summable (fun n : ℕ => q ^ ((n+1)*(n+2)/2) /
      (b ^ (n+1) * (1 + q ^ (n+1) / a))) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm_summable
    (a := a) (b := b) (q := q) ⟨hq, ha, hb⟩
  have hfun : (fun n : ℕ => a * RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm a b q n) =
      fun n : ℕ => q ^ ((n+1)*(n+2)/2) /
        (b ^ (n+1) * (1 + q ^ (n+1) / a)) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm]
    have htri : RNotesQseries.triangular (n+1) = (n+1)*(n+2)/2 := by
      have hh := RNotesQseries.two_mul_triangular (n+1)
      rw [show (n+1) * ((n+1)+1) = (n+1)*(n+2) by ring] at hh
      omega
    rw [htri]
    have hb1 : b ^ (n+1) ≠ 0 := pow_ne_zero _ hb
    rw [inv_pow]
    field_simp [ha, hb1]
    try ring
  have h' : Summable (fun n : ℕ =>
      a * RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm a b q n) :=
    (summable_mul_left_iff ha).mpr h
  rw [hfun] at h'
  exact h'

/-- The Entry 3.4.7 identity. -/
lemma identity_347 (q a b : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-1 / a) q (n + 1) ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q ^ n ≠ 0 ∧ 1 + q ^ (n + 1) / a ≠ 0)
    (hb : b ≠ 0) (hbfin : ∀ n : ℕ, qPoch (-q / b) q n ≠ 0)
    (hbinf : qPochInf (-q / b) q ≠ 0) :
    ((∑' n : ℕ, q ^ (n^2) /
        (((a ^ (n+1)) * (b ^ n)) * (qPoch (-1 / a) q (n+1)) * (qPoch (-q / b) q n))) +
      (∑' n : ℕ, qPoch ((-a) * q) q n * qPoch (-b) q (n+1) * q ^ (n+1))) =
      (qPochInf ((-a) * q) q / (qPochInf q q * qPochInf (-q / b) q)) *
        ((∑' n : ℕ, b ^ n * q ^ (n*(n+1)/2) / (1 + a * q^n)) +
          (1 / a) * (∑' n : ℕ, q ^ ((n+1)*(n+2)/2) /
            (b ^ (n+1) * (1 + q ^ (n+1) / a)))) := by
  have hden := denominatorAdmissible_347 q a b ha hb hfin hlin hbfin hbinf
  have hfirst : (∑' n : ℕ, q ^ (n^2) /
        (((a ^ (n+1)) * (b ^ n)) * (qPoch (-1 / a) q (n+1)) * (qPoch (-q / b) q n))) =
      RNotes.PartII.Chapter03.Entry_3_4_7.firstSeries a b q := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_7.firstSeries]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.firstTerm, qPoch_eq_finiteQPoch]
    have han : a ^ (n+1) ≠ 0 := pow_ne_zero _ ha
    have hbn : b ^ n ≠ 0 := pow_ne_zero _ hb
    rw [inv_pow, inv_pow]
    field_simp [han, hbn]
    try ring
  have hsecond : (∑' n : ℕ,
      qPoch ((-a) * q) q n * qPoch (-b) q (n+1) * q ^ (n+1)) =
      RNotes.PartII.Chapter03.Entry_3_4_7.secondSeries a b q := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_7.secondSeries]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.secondTerm, qPoch_eq_finiteQPoch]
  have hfirstL : (∑' n : ℕ, b ^ n * q ^ (n*(n+1)/2) / (1 + a * q^n)) =
      RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertSeries a b q := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertSeries]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm]
    have htri : RNotesQseries.triangular n = n*(n+1)/2 := by
      have hh := RNotesQseries.two_mul_triangular n
      omega
    rw [htri]
  have hsecondL : (∑' n : ℕ, q ^ ((n+1)*(n+2)/2) /
        (b ^ (n+1) * (1 + q ^ (n+1) / a))) =
      a * RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertSeries a b q := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertSeries, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm]
    have htri : RNotesQseries.triangular (n+1) = (n+1)*(n+2)/2 := by
      have hh := RNotesQseries.two_mul_triangular (n+1)
      rw [show (n+1) * ((n+1)+1) = (n+1)*(n+2) by ring] at hh
      omega
    rw [htri]
    have hb1 : b ^ (n+1) ≠ 0 := pow_ne_zero _ hb
    rw [inv_pow]
    field_simp [ha, hb1]
    try ring
  have hpref : qPochInf ((-a) * q) q / (qPochInf q q * qPochInf (-q / b) q) =
      RNotes.PartII.Chapter03.Entry_3_4_7.sourcePrefactor a b q := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_7.sourcePrefactor]
    simp only [qPochInf_eq_qPochhammerInfinity]
  have hcorr := RNotes.PartII.Chapter03.Entry_3_4_7.regularLocusIdentity
    ⟨hq, ha, hb⟩ hden
  unfold RNotes.PartII.Chapter03.Entry_3_4_7.statement at hcorr
  have hs : (1 / a) * (a * RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertSeries a b q) =
      RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertSeries a b q := by
    field_simp [ha]
  rw [hfirst, hsecond, hfirstL, hsecondL, hpref, hs]
  exact hcorr

end

end RamanujanLostNotebook.PartII


