-- Prove2me | Definitions.hex_1c.hex_6b.Def_RNotes_P2M_PartII_entry_3_4_8_aux
-- name    : RNotes_P2M_PartII_entry_3_4_8_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:49:08.144554+00:00
-- url     : https://prove2.me/theorems/1c6b06c6-fde4-5677-87d9-d562eb27cec2
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_4_8_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_4_8_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_4_8_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_66.hex_9d.Def_RNotes_PartII_Chapter03_Entry_3_4_8
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_4_8`.

The node's identity is `RNotes.PartII.Chapter03.Entry_3_4_8.statement` (the
conclusion of `regularLocusIdentity` on `printedDomain` and
`DenominatorAdmissible`); Entry 3.4.8 is the `b = 1` specialization of Entry
3.4.7, so all four summability obligations are transported from the Entry 3.4.7
summability lemmas through the bridge lemmas `*_eq_entry347_*`.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the first source series of Entry 3.4.8. -/
lemma first_summable_348 (a q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (fun n : ℕ =>
      qPoch (-1) q (n+1) * qPoch ((-a) * q) q n * q^(n+1)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_7.secondTerm_summable
    (a := a) (b := 1) (q := q) ⟨hq, ha, by norm_num⟩
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_7.secondTerm a 1 q =
      fun n : ℕ => qPoch (-1) q (n+1) * qPoch ((-a) * q) q n * q^(n+1) := by
    funext n
    rw [← RNotes.PartII.Chapter03.Entry_3_4_8.firstTerm_eq_entry347_secondTerm a q n]
    simp only [RNotes.PartII.Chapter03.Entry_3_4_8.firstTerm, qPoch_eq_finiteQPoch]
  have h' : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter03.Entry_3_4_7.secondTerm a 1 q n) := h
  rw [hfun] at h'
  exact h'

/-- Summability of the second source series of Entry 3.4.8. -/
lemma second_summable_348 (a q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (has : 1 + a ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-q / a) q n ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q^n ≠ 0 ∧ 1 + q^(n+1) / a ≠ 0) :
    Summable (fun n : ℕ =>
      q^(n^2) / ((a^n * qPoch (-q) q n) * qPoch (-q / a) q n)) := by
  have hfin' : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-q / a) q n ≠ 0 := by
    intro n
    rw [← qPoch_eq_finiteQPoch]
    exact hfin n
  have hden8 : RNotes.PartII.Chapter03.Entry_3_4_8.DenominatorAdmissible a q :=
    ⟨has, hfin', fun n => (hlin n).1, fun n => (hlin n).2⟩
  have hden7 := RNotes.PartII.Chapter03.Entry_3_4_8.to_entry347_denominatorAdmissible
    ⟨hq, ha⟩ hden8
  have h := RNotes.PartII.Chapter03.Entry_3_4_7.firstTerm_summable
    (a := a) (b := 1) (q := q) ⟨hq, ha, by norm_num⟩ hden7
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_7.firstTerm a 1 q =
      fun n : ℕ => (1 / (1 + a)) *
        (q^(n^2) / ((a^n * qPoch (-q) q n) * qPoch (-q / a) q n)) := by
    funext n
    rw [← RNotes.PartII.Chapter03.Entry_3_4_8.secondTerm_eq_entry347_firstTerm ha has n]
    congr 1
    simp only [RNotes.PartII.Chapter03.Entry_3_4_8.secondTerm, qPoch_eq_finiteQPoch]
    have han : a ^ n ≠ 0 := pow_ne_zero n ha
    rw [inv_pow]
    field_simp [han]
  have h' : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter03.Entry_3_4_7.firstTerm a 1 q n) := h
  rw [hfun] at h'
  exact (summable_mul_left_iff (div_ne_zero (by norm_num) has)).mp h'

/-- Summability of the nonnegative Lambert half of Entry 3.4.8. -/
lemma firstLambert_summable_348 (a q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (fun n : ℕ => q^(n*(n+1)/2) / (1 + a * q^n)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm_summable
    (a := a) (b := 1) (q := q) ⟨hq, ha, by norm_num⟩
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm a 1 q =
      fun n : ℕ => q^(n*(n+1)/2) / (1 + a * q^n) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm, one_pow, one_mul]
    have htri : RNotesQseries.triangular n = n*(n+1)/2 := by
      have hh := RNotesQseries.two_mul_triangular n
      omega
    rw [htri]
  have h' : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter03.Entry_3_4_7.firstLambertTerm a 1 q n) := h
  rw [hfun] at h'
  exact h'

/-- Summability of the negative Lambert half of Entry 3.4.8. -/
lemma secondLambert_summable_348 (a q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (fun n : ℕ => q^((n+1)*(n+2)/2) / (1 + q^(n+1) / a)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm_summable
    (a := a) (b := 1) (q := q) ⟨hq, ha, by norm_num⟩
  have hfun : RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm a 1 q =
      fun n : ℕ => a⁻¹ * (q^((n+1)*(n+2)/2) / (1 + q^(n+1) / a)) := by
    funext n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm, inv_one, one_pow,
      mul_one]
    have htri : RNotesQseries.triangular (n+1) = (n+1)*(n+2)/2 := by
      have hh := RNotesQseries.two_mul_triangular (n+1)
      rw [show (n+1) * ((n+1)+1) = (n+1)*(n+2) by ring] at hh
      omega
    rw [htri]
    ring
  have h' : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter03.Entry_3_4_7.secondLambertTerm a 1 q n) := h
  rw [hfun] at h'
  exact (summable_mul_left_iff (inv_ne_zero ha)).mp h'

/-- The Entry 3.4.8 identity. -/
lemma identity_348 (a q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (has : 1 + a ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-q / a) q n ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q^n ≠ 0 ∧ 1 + q^(n+1) / a ≠ 0) :
    ((∑' n : ℕ, qPoch (-1 : ℂ) q (n+1) * qPoch ((-a) * q) q n * q^(n+1)) +
      (1 / (1 + a)) * (∑' n : ℕ, q^(n^2) / ((a^n * qPoch (-q) q n) * qPoch (-q / a) q n))) =
      (qPochInf ((-a) * q) q / qPochInf (q^2) (q^2)) *
        ((∑' n : ℕ, q^(n*(n+1)/2) / (1 + a * q^n)) +
          (1 / a) * (∑' n : ℕ, q^((n+1)*(n+2)/2) / (1 + q^(n+1) / a))) := by
  have hfirstEq : (∑' n : ℕ,
      qPoch (-1 : ℂ) q (n+1) * qPoch ((-a) * q) q n * q^(n+1)) =
      RNotes.PartII.Chapter03.Entry_3_4_8.firstSeries a q := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_8.firstSeries]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_8.firstTerm, qPoch_eq_finiteQPoch]
  have hsecondEq : (∑' n : ℕ,
      q^(n^2) / ((a^n * qPoch (-q) q n) * qPoch (-q / a) q n)) =
      RNotes.PartII.Chapter03.Entry_3_4_8.secondSeries a q := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_8.secondSeries]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_8.secondTerm, qPoch_eq_finiteQPoch]
    have han : a ^ n ≠ 0 := pow_ne_zero n ha
    rw [inv_pow]
    field_simp [han]
  rw [hfirstEq, hsecondEq]
  have hfin' : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-q / a) q n ≠ 0 := by
    intro n
    rw [← qPoch_eq_finiteQPoch]
    exact hfin n
  have hden : RNotes.PartII.Chapter03.Entry_3_4_8.DenominatorAdmissible a q :=
    ⟨has, hfin', fun n => (hlin n).1, fun n => (hlin n).2⟩
  have hcorr := RNotes.PartII.Chapter03.Entry_3_4_8.regularLocusIdentity ⟨hq, ha⟩ hden
  unfold RNotes.PartII.Chapter03.Entry_3_4_8.statement at hcorr
  have hpref : RNotes.PartII.Chapter03.Entry_3_4_8.sourcePrefactor a q =
      qPochInf ((-a) * q) q / qPochInf (q^2) (q^2) := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_8.sourcePrefactor]
    simp only [qPochInf_eq_qPochhammerInfinity]
  have hfirst : RNotes.PartII.Chapter03.Entry_3_4_8.firstLambertSeries a q =
      ∑' n : ℕ, q^(n*(n+1)/2) / (1 + a * q^n) := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_8.firstLambertSeries]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_8.firstLambertTerm]
    have htri : RNotesQseries.triangular n = n*(n+1)/2 := by
      have hh := RNotesQseries.two_mul_triangular n
      omega
    rw [htri]
  have hsecond : RNotes.PartII.Chapter03.Entry_3_4_8.secondLambertSeries a q =
      a⁻¹ * ∑' n : ℕ, q^((n+1)*(n+2)/2) / (1 + q^(n+1) / a) := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_8.secondLambertSeries, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_8.secondLambertTerm]
    have htri : RNotesQseries.triangular (n+1) = (n+1)*(n+2)/2 := by
      have hh := RNotesQseries.two_mul_triangular (n+1)
      rw [show (n+1) * ((n+1)+1) = (n+1)*(n+2) by ring] at hh
      omega
    rw [htri]
    ring
  rw [hpref, hfirst, hsecond] at hcorr
  simpa [one_div] using hcorr

end

end RamanujanLostNotebook.PartII


