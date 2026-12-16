-- Prove2me | Definitions.hex_6b.hex_9e.Def_RNotes_P2M_PartII_entry_3_3_1_aux
-- name    : RNotes_P2M_PartII_entry_3_3_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:42:24.374081+00:00
-- url     : https://prove2.me/theorems/6b9e1433-53c8-5a5a-bbbc-10f7e1159400
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_3_1_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_3_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_3_1_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_32.hex_60.Def_RNotes_PartII_Chapter03_Entry_3_3_1
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_3_1`.

The node is `RNotes.PartII.Chapter03.Entry_3_3_1.entry_3_3_1` on
`sourceDomain` and `DenominatorAdmissible`; the node's two series are the
rnote `firstSeries`/`secondSeries` with platform `qPoch` in place of
`finiteQPoch`, and the node's product is `(1 - c⁻¹)` times the rnote
`sourceProduct`.  Summability is transported from the `1ψ1` file through the
specialization lemmas `positiveTerm_specialization` and
`negativeTerm_specialization`.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The rnote `sourceDomain` from the node's hypotheses.  `q ≠ 0` follows
from the strict annulus inequality. -/
lemma sourceDomain_331 (q a b c : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hann : ‖a * b * q ^ 2 / c‖ < ‖b * q‖) (hbq : ‖b * q‖ < 1) :
    RNotes.PartII.Chapter03.Entry_3_3_1.sourceDomain a b c q := by
  have hq0 : q ≠ 0 := by
    intro hq0
    rw [hq0] at hann
    simp at hann
  exact ⟨hq, hann, hbq, ha, hb, hc, hq0⟩

/-- The rnote `DenominatorAdmissible` from the node's shifted hypothesis.
The zeroth prefixes are `1`. -/
lemma denominatorAdmissible_331 (q a b c : ℂ)
    (hfin : ∀ n : ℕ, qPoch (a * q) (q ^ 2) (n + 1) ≠ 0 ∧
      qPoch (b * q / c) (q ^ 2) (n + 1) ≠ 0) :
    RNotes.PartII.Chapter03.Entry_3_3_1.DenominatorAdmissible a b c q := by
  constructor
  · intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [← qPoch_eq_finiteQPoch]
      exact (hfin n).1
  · intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [← qPoch_eq_finiteQPoch]
      exact (hfin n).2

/-- Summability of the first unilateral series of Entry 3.3.1. -/
lemma first_summable_331 (q a b c : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hann : ‖a * b * q ^ 2 / c‖ < ‖b * q‖) (hbq : ‖b * q‖ < 1)
    (hfin : ∀ n : ℕ, qPoch (a * q) (q ^ 2) (n + 1) ≠ 0 ∧
      qPoch (b * q / c) (q ^ 2) (n + 1) ≠ 0) :
    Summable (fun n : ℕ =>
      ((((qPoch ((c * q) / b) (q ^ (2)) (n)) /
        (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n)))) := by
  have hsrc := sourceDomain_331 q a b c hq ha hb hc hann hbq
  have hden := denominatorAdmissible_331 q a b c hfin
  have h := RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm_summable
    (A := c * q / b) (B := a * q ^ 3) (Q := q ^ 2) (z := b * q)
    (RNotes.PartII.Chapter03.Entry_3_3_1.specializedDomain hsrc)
    (RNotes.PartII.Chapter03.Entry_3_3_1.specializedDenominators hsrc hden)
  have hfactor : 1 - a * q ≠ 0 := by
    have hprefix := hden.1 1
    simpa [RNotes.Upstream.finiteQPoch] using hprefix
  have hfun : RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm
      (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) =
      fun n : ℕ => (1 - a * q) *
        ((((qPoch ((c * q) / b) (q ^ (2)) (n)) /
          (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n))) := by
    funext n
    rw [RNotes.PartII.Chapter03.Entry_3_3_1.positiveTerm_specialization hsrc hden n]
    simp only [RNotes.PartII.Chapter03.Entry_3_3_1.firstTerm, qPoch_eq_finiteQPoch]
    rw [mul_pow]
    ring
  have h' : Summable (fun n : ℕ => (1 - a * q) *
      ((((qPoch ((c * q) / b) (q ^ (2)) (n)) /
        (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n)))) := by
    rw [← hfun]
    exact h
  exact (summable_mul_left_iff hfactor).mp h'

/-- Summability of the second unilateral series of Entry 3.3.1. -/
lemma second_summable_331 (q a b c : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hann : ‖a * b * q ^ 2 / c‖ < ‖b * q‖) (hbq : ‖b * q‖ < 1)
    (hfin : ∀ n : ℕ, qPoch (a * q) (q ^ 2) (n + 1) ≠ 0 ∧
      qPoch (b * q / c) (q ^ 2) (n + 1) ≠ 0) :
    Summable (fun n : ℕ =>
      (((((qPoch (q / a) (q ^ (2)) (n)) /
        (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) /
        (c ^ (n+1)))) := by
  have hsrc := sourceDomain_331 q a b c hq ha hb hc hann hbq
  have hden := denominatorAdmissible_331 q a b c hfin
  have h := RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm_summable
    (A := c * q / b) (B := a * q ^ 3) (Q := q ^ 2) (z := b * q)
    (RNotes.PartII.Chapter03.Entry_3_3_1.specializedDomain hsrc)
    (RNotes.PartII.Chapter03.Entry_3_3_1.specializedDenominators hsrc hden)
  have hfactor : 1 - a * q ≠ 0 := by
    have hprefix := hden.1 1
    simpa [RNotes.Upstream.finiteQPoch] using hprefix
  have hfun : RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm
      (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) =
      fun n : ℕ => (-(1 - a * q)) *
        (((((qPoch (q / a) (q ^ (2)) (n)) /
          (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) /
          (c ^ (n+1))) := by
    funext n
    rw [RNotes.PartII.Chapter03.Entry_3_3_1.negativeTerm_specialization hsrc hden n]
    simp only [RNotes.PartII.Chapter03.Entry_3_3_1.secondTerm, qPoch_eq_finiteQPoch]
    rw [mul_pow]
    ring
  have h' : Summable (fun n : ℕ => (-(1 - a * q)) *
      (((((qPoch (q / a) (q ^ (2)) (n)) /
        (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) /
        (c ^ (n+1)))) := by
    rw [← hfun]
    exact h
  exact (summable_mul_left_iff (neg_ne_zero.mpr hfactor)).mp h'

/-- The Entry 3.3.1 identity. -/
lemma identity_331 (q a b c : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hann : ‖a * b * q ^ 2 / c‖ < ‖b * q‖) (hbq : ‖b * q‖ < 1)
    (hfin : ∀ n : ℕ, qPoch (a * q) (q ^ 2) (n + 1) ≠ 0 ∧
      qPoch (b * q / c) (q ^ 2) (n + 1) ≠ 0) :
    ((∑' n : ℕ, ((((qPoch ((c * q) / b) (q ^ (2)) (n)) / (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n)))) - (∑' n : ℕ, (((((qPoch (q / a) (q ^ (2)) (n)) / (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) / (c ^ (n+1))))) =
      (((((((1 : ℂ) - ((1 : ℂ) / c)) * (qPochInf ((q ^ (2)) / c) (q ^ (2)))) * (qPochInf (((a * b) * (q ^ (2))) / c) (q ^ (2)))) * (qPochInf (q ^ (2)) (q ^ (2)))) * (qPochInf (c * (q ^ (2))) (q ^ (2)))) / ((((qPochInf ((a * q) / c) (q ^ (2))) * (qPochInf ((b * q) / c) (q ^ (2)))) * (qPochInf (a * q) (q ^ (2)))) * (qPochInf (b * q) (q ^ (2))))) := by
  have hsrc := sourceDomain_331 q a b c hq ha hb hc hann hbq
  have hden := denominatorAdmissible_331 q a b c hfin
  have hfirst : (∑' n : ℕ, ((((qPoch ((c * q) / b) (q ^ (2)) (n)) / (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n)))) =
      RNotes.PartII.Chapter03.Entry_3_3_1.firstSeries a b c q := by
    rw [RNotes.PartII.Chapter03.Entry_3_3_1.firstSeries]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_3_1.firstTerm, qPoch_eq_finiteQPoch]
    rw [mul_pow]
    ring
  have hsecond : (∑' n : ℕ, (((((qPoch (q / a) (q ^ (2)) (n)) / (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) / (c ^ (n+1)))) =
      RNotes.PartII.Chapter03.Entry_3_3_1.secondSeries a b c q := by
    rw [RNotes.PartII.Chapter03.Entry_3_3_1.secondSeries]
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_3_1.secondTerm, qPoch_eq_finiteQPoch]
    rw [mul_pow]
    ring
  have hpref : (((((((1 : ℂ) - ((1 : ℂ) / c)) * (qPochInf ((q ^ (2)) / c) (q ^ (2)))) * (qPochInf (((a * b) * (q ^ (2))) / c) (q ^ (2)))) * (qPochInf (q ^ (2)) (q ^ (2)))) * (qPochInf (c * (q ^ (2))) (q ^ (2)))) / ((((qPochInf ((a * q) / c) (q ^ (2))) * (qPochInf ((b * q) / c) (q ^ (2)))) * (qPochInf (a * q) (q ^ (2)))) * (qPochInf (b * q) (q ^ (2))))) =
      (1 - c⁻¹) * RNotes.PartII.Chapter03.Entry_3_3_1.sourceProduct a b c q := by
    rw [RNotes.PartII.Chapter03.Entry_3_3_1.sourceProduct]
    simp only [qPochInf_eq_qPochhammerInfinity]
    ring
  have hcorr := RNotes.PartII.Chapter03.Entry_3_3_1.entry_3_3_1 a b c q hsrc hden
  unfold RNotes.PartII.Chapter03.Entry_3_3_1.statement at hcorr
  rw [hfirst, hsecond, hpref]
  exact hcorr

end

end RamanujanLostNotebook.PartII


