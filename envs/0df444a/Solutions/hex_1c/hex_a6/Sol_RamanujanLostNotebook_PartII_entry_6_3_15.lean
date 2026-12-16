-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_3_15
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:32:19.125593+00:00
-- url     : https://prove2.me/submissions/9e8a0c2b-9467-4a34-bcbf-09296553b929

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_dd.hex_74.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Final
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_3_15`

Title: Cubic-root filtered expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.3.15, p. 127.
Follows from: `RNotes.PartII.Chapter06.Entry_6_3_15_Final.entry_6_3_15`. rnote proves `Entry_6_3_15.literalStatement q` for every |q|<1 by specializing Entry 6.3.9 at a = -omega and a = -omega^2 (omega a primitive cube root of unity) and adding. The statement is the same as the node: sum (q;q)_(2n) q^(2n)/(q^6;q^6)_n = (3/2) sum q^(18n^2+3n)(1 - q^(12n+3) + q^(18n+6) - q^(30n+15)) - ((q;q)_inf/(2 (q^6;q^6)_inf)) sum (-1)^n q^(3n^2+2n)(1+q^(2n+1)). The node's hden1,
hden2 are automatic on the disk.
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: Node writes the product term as (qPochInf q q)/(2 * qPochInf (q^6) (q^6)); rnote as (1/2) * ((q;q)_inf/(q^6;q^6)_inf) (equal).
Difference: Node's hden1, hden2 are redundant for |q|<1.
Difference: The node also concludes Summable and Multipliable conjuncts that are not part of the rnote theorem statement (rnote states only the equality of tsums); the Multipliable facts follow from the convergence lemmas for qPochhammerInfinity on the unit disk, and summability of the literal quotient terms has to be derived from the summability lemmas of the denominator-cleared series (see note).
-/
namespace RamanujanLostNotebook.PartII

open RNotes
open RNotes.PartII.Chapter06

private lemma qPoch_prod_form : ∀ (x y : ℂ) (m : ℕ),
    RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
  intro x y m
  induction m with
  | zero => simp [RNotesQseries.qPoch_zero]
  | succ m ih => rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]

private lemma qPoch_eq_finite : ∀ (x y : ℂ) (m : ℕ),
    qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
  intro x y m
  change qPoch x y m = RNotesQseries.qPoch x y m
  rw [qPoch_prod_form]
  rfl

private lemma qPochInf_eq (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := by
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open RNotes.PartII.Chapter06
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (q ^ 6) (q ^ 6) k ≠ 0)
    (hden2 : (qPochInf (q ^ 6) (q ^ 6)) ≠ 0) :
    (Summable (fun n : ℕ => (((qPoch q q (2 * n)) * (q ^ (2 * n))) / (qPoch (q ^ 6) (q ^ 6) n)))) ∧
    (Summable (fun n : ℕ => ((q ^ (((18 * n) * n) + (3 * n))) * (((1 - (q ^ ((12 * n) + 3))) + (q ^ ((18 * n) + 6))) - (q ^ ((30 * n) + 15)))))) ∧
    (Summable (fun n : ℕ => ((((-1) ^ n) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 + (q ^ ((2 * n) + 1)))))) ∧
    (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 6) * (q ^ 6) ^ k)) ∧
    ((∑' n : ℕ, (((qPoch q q (2 * n)) * (q ^ (2 * n))) / (qPoch (q ^ 6) (q ^ 6) n))) = (((3 / 2) * (∑' n : ℕ, ((q ^ (((18 * n) * n) + (3 * n))) * (((1 - (q ^ ((12 * n) + 3))) + (q ^ ((18 * n) + 6))) - (q ^ ((30 * n) + 15)))))) - (((qPochInf q q) / (2 * (qPochInf (q ^ 6) (q ^ 6)))) * (∑' n : ℕ, ((((-1) ^ n) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 + (q ^ ((2 * n) + 1)))))))) := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 : Summable (fun n : ℕ =>
      (qPoch q q (2 * n) * q ^ (2 * n)) / qPoch (q ^ 6) (q ^ 6) n) := by
    have h := RNotes.PartII.Chapter06.Entry_6_3_15_Products.leftTerm_summable q hq
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_3_15.leftTerm, qPoch_eq_finite]
  have h2 : Summable (fun n : ℕ =>
      q ^ ((18 * n) * n + 3 * n) *
        ((1 - q ^ (12 * n + 3)) + q ^ (18 * n + 6) - q ^ (30 * n + 15))) := by
    have h := RNotes.PartII.Chapter06.Entry_6_3_15_Final.firstRightTerm_summable q hq
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_3_15.firstRightTerm]
    ring_nf
  have h3 : Summable (fun n : ℕ =>
      ((-1 : ℂ) ^ n * q ^ ((3 * n) * n + 2 * n)) * (1 + q ^ (2 * n + 1))) := by
    have h := RNotes.PartII.Chapter06.Entry_6_3_15_Main.psiTerm_summable (-1) q hq
    apply h.congr
    intro n
    have hpow : (-1 : ℂ) ^ (3 * n) = (-1) ^ n := by
      rw [pow_mul]
      norm_num
    simp only [RNotes.PartII.Chapter06.Entry_6_3_15_Iteration.psiTerm, pow_two]
    rw [hpow]
    ring
  have h4 : Multipliable (fun k : ℕ => 1 - q * q ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor q q)
    exact (RNotes.qPochhammer_converges q q hq).multipliable
  have h5 : Multipliable (fun k : ℕ => 1 - (q ^ 6) * (q ^ 6) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 6) (q ^ 6))
    exact (RNotes.qPochhammer_converges (q ^ 6) (q ^ 6) hq6).multipliable
  have h6 : (∑' n : ℕ, ((qPoch q q (2 * n) * q ^ (2 * n)) / qPoch (q ^ 6) (q ^ 6) n)) =
      (3 / 2) * (∑' n : ℕ, (q ^ ((18 * n) * n + 3 * n) *
        ((1 - q ^ (12 * n + 3)) + q ^ (18 * n + 6) - q ^ (30 * n + 15)))) -
        ((qPochInf q q) / (2 * (qPochInf (q ^ 6) (q ^ 6)))) *
          (∑' n : ℕ, (((-1 : ℂ) ^ n * q ^ ((3 * n) * n + 2 * n)) *
            (1 + q ^ (2 * n + 1)))) := by
    have hp := RNotes.PartII.Chapter06.Entry_6_3_15_Final.entry_6_3_15 q hq
    unfold RNotes.PartII.Chapter06.Entry_6_3_15.literalStatement at hp
    have hleft : (∑' n : ℕ, ((qPoch q q (2 * n) * q ^ (2 * n)) / qPoch (q ^ 6) (q ^ 6) n)) =
        RNotes.PartII.Chapter06.Entry_6_3_15.leftSeries q := by
      unfold RNotes.PartII.Chapter06.Entry_6_3_15.leftSeries
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_3_15.leftTerm, qPoch_eq_finite]
    have hfirst : (∑' n : ℕ, (q ^ ((18 * n) * n + 3 * n) *
        ((1 - q ^ (12 * n + 3)) + q ^ (18 * n + 6) - q ^ (30 * n + 15)))) =
        RNotes.PartII.Chapter06.Entry_6_3_15.firstRightSeries q := by
      unfold RNotes.PartII.Chapter06.Entry_6_3_15.firstRightSeries
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_3_15.firstRightTerm]
      ring_nf
    have hsecond : (∑' n : ℕ, (((-1 : ℂ) ^ n * q ^ ((3 * n) * n + 2 * n)) *
        (1 + q ^ (2 * n + 1)))) =
        RNotes.PartII.Chapter06.Entry_6_3_15.secondRightSeries q := by
      unfold RNotes.PartII.Chapter06.Entry_6_3_15.secondRightSeries
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_3_15.secondRightTerm, pow_two]
      ring
    rw [hleft, hfirst, hsecond]
    rw [hp]
    simp only [RNotes.PartII.Chapter06.Entry_6_3_15.rightProductFactor, qPochInf_eq]
    ring
  exact ⟨h1, h2, h3, h4, h5, h6⟩
