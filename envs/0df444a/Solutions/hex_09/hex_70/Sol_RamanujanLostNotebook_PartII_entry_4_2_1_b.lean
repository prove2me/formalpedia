-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:35.368398+00:00
-- url     : https://prove2.me/submissions/42e6289d-f77b-49f4-b986-d45f957323c4

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_cd.hex_11.Def_RNotes_PartII_Chapter04_Entry_4_2_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_1_b`

Title: Equality of the two Rogers series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.1, p. 83, eq. (4.2.1), second equality.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_1.second_identity`. rnote proves middleSeries a q = thirdSeries a q for all complex a and ‖q‖<1 (the source's term split and index shift, with no division by (aq;q)_inf). thirdTerm a q n = baseTerm * (1 - a^2 q^(4n+2)) is the node's left-hand summand (exponent 2n^2+C(n,2)+n = n(5n+1)/2), and middleSeries = 1 + sum of the (n+1)-shifted terms by splitting off the n=0 term; summabilities are `middleTerm_summable`,
`thirdTerm_summable`. The node's second conjunct is therefore second_identity combined with `sum_add_tsum_nat_add`.
Difference: Node states HasSum of the n>=0 series with factor (1 - a^2 q^(4n+2)) to (tail sum + 1); rnote states equality of two tsums (middleSeries and thirdSeries) and needs the n=0 split (middleTerm 0 = 1).
Difference: Node's Summable conjunct is about the shifted tail (n+1) middle terms; rnote has summability of the unshifted middleTerm and so a shift lemma `summable_nat_add_iff` is needed.
Difference: Exponent written as n(5n+1)/2 (natural division) in node, 2n^2+C(n,2)+n in rnote.
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) q n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (2 * n) * q ^ (n * (5 * n + 1) / 2) / qPoch q q n)
      ((∑' n : ℕ,
        (-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1)) + (1)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hqPoch_eq : ∀ (x y : ℂ) (m : ℕ),
      qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
    intro x y m
    change qPoch x y m = RNotesQseries.qPoch x y m
    rw [hqPoch_prod]
    rfl
  have hmiddle : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm_summable a q hq
  have hthird : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.thirdTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_1.thirdTerm_summable a q hq
  have hid := RNotes.PartII.Chapter04.Entry_4_2_1.second_identity a q hq
  have hmiddleTail : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm a q (n + 1)) :=
    (summable_nat_add_iff 1).2 hmiddle
  have htailEq : (fun n : ℕ =>
        (-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1)) =
      (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm a q (n + 1)) := by
    funext n
    rw [show (n + 1) - 1 = n by omega]
    simp only [RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm,
      RNotes.PartII.Chapter04.Entry_4_2_1.regularizedAlphaCore, hqPoch_eq]
    have hexp : (n + 1) * (5 * (n + 1) - 1) / 2 =
        2 * (n + 1) ^ 2 + (n + 1).choose 2 := by
      rw [← RNotes.PartII.Chapter04.Entry_4_2_1.sourceMiddleExponent_eq_printed (n + 1)]
      rfl
    rw [hexp]
    ring
  have hnodeEq : (fun n : ℕ =>
        (-1 : ℂ) ^ n * qPoch (a * q) q n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (2 * n) * q ^ (n * (5 * n + 1) / 2) / qPoch q q n) =
      (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.thirdTerm a q n) := by
    funext n
    simp only [RNotes.PartII.Chapter04.Entry_4_2_1.thirdTerm,
      RNotes.PartII.Chapter04.Entry_4_2_1.baseTerm, hqPoch_eq]
    have hexp : n * (5 * n + 1) / 2 = 2 * n ^ 2 + n.choose 2 + n := by
      rw [← RNotes.PartII.Chapter04.Entry_4_2_1.sourceThirdExponent_eq_printed n]
      rfl
    rw [hexp]
    ring
  refine ⟨?_, ?_⟩
  · rw [htailEq]
    exact hmiddleTail
  · have hnodeHas : HasSum (fun n : ℕ =>
        (-1 : ℂ) ^ n * qPoch (a * q) q n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (2 * n) * q ^ (n * (5 * n + 1) / 2) / qPoch q q n)
        (RNotes.PartII.Chapter04.Entry_4_2_1.thirdSeries a q) := by
      rw [hnodeEq]
      exact hthird.hasSum
    convert hnodeHas using 1
    rw [← hid, htailEq]
    have hsplit := hmiddle.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hsplit
    have h0 : RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm a q 0 = 1 := by
      rw [RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm_zero]
      simp [RNotes.PartII.Chapter04.Entry_4_2_1.baseTerm]
    rw [h0] at hsplit
    simp only [RNotes.PartII.Chapter04.Entry_4_2_1.middleSeries]
    rw [← hsplit]
    ring
