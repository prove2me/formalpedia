-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_4_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:33:24.49982+00:00
-- url     : https://prove2.me/submissions/665658d6-1a75-425e-a2fa-52bd34632581

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_4f.hex_b9.Def_RNotes_PartII_Chapter06_Entry_6_4_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_4_5`

Title: Combined residue-class expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.4.5, p. 132.
Follows from: `RNotes.PartII.Chapter06.Entry_6_4_5.entry`. Same identity: sum_n (-1)^n a^(2n) q^(n(3n+1)/2)/(-aq;q^3)_(n+1) + sum_n (-1)^n a^(2n+1) q^((n+1)(3n+2)/2)/(-aq^2;q^3)_(n+1) = sum a^(3n) q^(3n(3n+1)/2)(1 - a^2 q^(6n+3)), obtained by adding Entries 6.4.3 and 6.4.4; hypotheses |q|<1 and both finite families nonzero (the node's hden1, hden2). Summability of both literal rows: literalTerms_summable. Pole-safe form also proved.
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: Node's hypotheses are for all prefixes k; rnote's for lengths n+1 (weaker).
Difference: Node's third Summable conjunct (the right-hand row) is not stated separately in rnote's theorem (it is Entry_6_4_3.rightMainTerm_summable).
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

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open RNotes.PartII.Chapter06
theorem solution (q a : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch ((-a) * q) (q ^ 3) k ≠ 0)
    (hden2 : ∀ k : ℕ, qPoch ((-a) * (q ^ 2)) (q ^ 3) k ≠ 0) :
    (Summable (fun n : ℕ => (((((-1) ^ n) * (a ^ (2 * n))) * (q ^ ((n * ((3 * n) + 1)) / 2))) / (qPoch ((-a) * q) (q ^ 3) (n + 1))))) ∧
    (Summable (fun n : ℕ => (((((-1) ^ n) * (a ^ ((2 * n) + 1))) * (q ^ (((n + 1) * ((3 * n) + 2)) / 2))) / (qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1))))) ∧
    (Summable (fun n : ℕ => (((a ^ (3 * n)) * (q ^ (((3 * n) * ((3 * n) + 1)) / 2))) * (1 - ((a ^ 2) * (q ^ ((6 * n) + 3))))))) ∧
    (((∑' n : ℕ, (((((-1) ^ n) * (a ^ (2 * n))) * (q ^ ((n * ((3 * n) + 1)) / 2))) / (qPoch ((-a) * q) (q ^ 3) (n + 1)))) + (∑' n : ℕ, (((((-1) ^ n) * (a ^ ((2 * n) + 1))) * (q ^ (((n + 1) * ((3 * n) + 2)) / 2))) / (qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1))))) = (∑' n : ℕ, (((a ^ (3 * n)) * (q ^ (((3 * n) * ((3 * n) + 1)) / 2))) * (1 - ((a ^ 2) * (q ^ ((6 * n) + 3))))))) := by
  have hreg : RNotes.PartII.Chapter06.Entry_6_4_5.LiteralAdmissible a q := by
    refine ⟨?_, ?_⟩
    · intro n
      have h := hden1 (n + 1)
      rw [qPoch_eq_finite] at h
      simpa using h
    · intro n
      have h := hden2 (n + 1)
      rw [qPoch_eq_finite] at h
      simpa using h
  have h1 : Summable (fun n : ℕ =>
      ((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (3 * n + 1) / 2)) /
        qPoch ((-a) * q) (q ^ 3) (n + 1)) := by
    have h := (RNotes.PartII.Chapter06.Entry_6_4_5.literalTerms_summable a q hq hreg).1
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_4_5.firstTerm, qPoch_eq_finite]
  have h2 : Summable (fun n : ℕ =>
      ((-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ ((n + 1) * (3 * n + 2) / 2)) /
        qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1)) := by
    have h := (RNotes.PartII.Chapter06.Entry_6_4_5.literalTerms_summable a q hq hreg).2
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_4_5.secondTerm, qPoch_eq_finite]
  have h3 : Summable (fun n : ℕ =>
      (a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
        (1 - a ^ 2 * q ^ (6 * n + 3)))) := by
    have h := RNotes.PartII.Chapter06.Entry_6_4_3.rightMainTerm_summable a q hq
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_4_3.rightMainTerm]
  have h4 : (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (3 * n + 1) / 2)) /
        qPoch ((-a) * q) (q ^ 3) (n + 1)) +
      (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ ((n + 1) * (3 * n + 2) / 2)) /
        qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1)) =
      (∑' n : ℕ, (a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
        (1 - a ^ 2 * q ^ (6 * n + 3)))) := by
    have hp := RNotes.PartII.Chapter06.Entry_6_4_5.entry a q hq hreg
    unfold RNotes.PartII.Chapter06.Entry_6_4_5.literalStatement at hp
    have hfirst : (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (3 * n + 1) / 2)) /
        qPoch ((-a) * q) (q ^ 3) (n + 1)) =
        RNotes.PartII.Chapter06.Entry_6_4_5.firstSeries a q := by
      unfold RNotes.PartII.Chapter06.Entry_6_4_5.firstSeries
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_4_5.firstTerm, qPoch_eq_finite]
    have hsecond : (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ (2 * n + 1) *
        q ^ ((n + 1) * (3 * n + 2) / 2)) /
        qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1)) =
        RNotes.PartII.Chapter06.Entry_6_4_5.secondSeries a q := by
      unfold RNotes.PartII.Chapter06.Entry_6_4_5.secondSeries
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_4_5.secondTerm, qPoch_eq_finite]
    have hright : (∑' n : ℕ, (a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
        (1 - a ^ 2 * q ^ (6 * n + 3)))) =
        ∑' n : ℕ, RNotes.PartII.Chapter06.Entry_6_4_5.rightTerm a q n := by
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_4_5.rightTerm]
    rw [hfirst, hsecond, hright]
    exact hp
  exact ⟨h1, h2, h3, h4⟩
