-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_16
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:52:37.449998+00:00
-- url     : https://prove2.me/submissions/fbce9d29-ebc2-4c2e-a68b-46e3b7f159ed

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_d9.hex_47.Def_RNotes_PartII_Chapter01_Entry_1_4_16
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_16`

Title: Euler-product quadratic decomposition.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.16, p. 21, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_16.identity`. `Entry_1_4_16.identity` on ‖q‖<1, all a: (q;q^2)_infty * left = (a*q^2;q^2)_infty * first - (a*q;q^2)_infty * second, with the node's series.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). Summability is implicit in the differentiability lemmas only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * q ^ (n * (n + 1)) / qPoch (q ^ 2) (q ^ 2) n) ∧
    Summable (fun n : ℕ => qPoch (a * q) (q ^ 2) n * q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) ∧
    Summable (fun n : ℕ =>
      qPoch (a * q ^ 2) (q ^ 2) n * q ^ (2 * n ^ 2 + 3 * n + 1) / qPoch q q (2 * n + 1)) ∧
    qPochInf q (q ^ 2) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * q ^ (n * (n + 1)) /
          qPoch (q ^ 2) (q ^ 2) n) =
      qPochInf (a * q ^ 2) (q ^ 2) *
          (∑' n : ℕ, qPoch (a * q) (q ^ 2) n * q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) -
        qPochInf (a * q) (q ^ 2) *
          (∑' n : ℕ, qPoch (a * q ^ 2) (q ^ 2) n * q ^ (2 * n ^ 2 + 3 * n + 1) /
            qPoch q q (2 * n + 1)) := by
  have htermL : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) *
      q ^ (n * (n + 1)) / qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_16.leftTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_16.leftTerm
    rfl
  have htermF : (fun n : ℕ => qPoch (a * q) (q ^ 2) n *
      q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_16.firstRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_16.firstRightTerm
    rfl
  have htermS : (fun n : ℕ => qPoch (a * q ^ 2) (q ^ 2) n *
      q ^ (2 * n ^ 2 + 3 * n + 1) / qPoch q q (2 * n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_16.secondRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_16.secondRightTerm
    rfl
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_16.chapterDomain q := hq
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have htri_le_lin (n : ℕ) : RNotesQseries.triangular n ≤ n * (n + 1) := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have htri_le_first (n : ℕ) : RNotesQseries.triangular n ≤ 2 * n ^ 2 + n := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have htri_le_second (n : ℕ) : RNotesQseries.triangular n ≤ 2 * n ^ 2 + 3 * n + 1 := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have hsumL : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * q ^ (n * (n + 1)) /
        qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermL]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q) q hq
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hbase0 : Summable (fun n : ℕ => (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular 1 q zero_le_one hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ => (C * D) * ((1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_16.leftTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
    have hqpow : ‖q‖ ^ (n * (n + 1)) ≤ (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n := by
      simpa [one_pow] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_lin n)
    have h1 : ‖RNotes.Upstream.finiteQPoch (a * q) q (2 * n)‖ * ‖q‖ ^ (n * (n + 1)) ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC (2 * n)) hqpow (pow_nonneg (norm_nonneg q) _) hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a * q) q (2 * n)‖ * ‖q‖ ^ (n * (n + 1)) *
        ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
      mul_le_mul h1 (hD n) (norm_nonneg _)
        (mul_nonneg hC0 (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg q) _)))
    convert h2 using 1 <;> ring
  have hsumF : Summable (fun n : ℕ => qPoch (a * q) (q ^ 2) n *
      q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) := by
    rw [htermF]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q) (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hbase0 : Summable (fun n : ℕ => (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular 1 q zero_le_one hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ => (C * D) * ((1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_16.firstRightTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow]
    have hqpow : ‖q‖ ^ (2 * n ^ 2 + n) ≤ (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n := by
      simpa [one_pow] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_first n)
    have h1 : ‖RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n‖ *
        ‖q‖ ^ (2 * n ^ 2 + n) ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hqpow (pow_nonneg (norm_nonneg q) _) hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n‖ *
        ‖q‖ ^ (2 * n ^ 2 + n) * ‖(RNotes.Upstream.finiteQPoch q q (2 * n))⁻¹‖ ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
      mul_le_mul h1 (hD (2 * n)) (norm_nonneg _)
        (mul_nonneg hC0 (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg q) _)))
    convert h2 using 1 <;> ring
  have hsumS : Summable (fun n : ℕ =>
      qPoch (a * q ^ 2) (q ^ 2) n * q ^ (2 * n ^ 2 + 3 * n + 1) /
        qPoch q q (2 * n + 1)) := by
    rw [htermS]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q ^ 2) (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hbase0 : Summable (fun n : ℕ => (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular 1 q zero_le_one hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ => (C * D) * ((1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_16.secondRightTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow]
    have hqpow : ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1) ≤ (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n := by
      simpa [one_pow] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_second n)
    have h1 : ‖RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n‖ *
        ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1) ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hqpow (pow_nonneg (norm_nonneg q) _) hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n‖ *
        ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1) * ‖(RNotes.Upstream.finiteQPoch q q (2 * n + 1))⁻¹‖ ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
      mul_le_mul h1 (hD (2 * n + 1)) (norm_nonneg _)
        (mul_nonneg hC0 (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg q) _)))
    convert h2 using 1 <;> ring
  have hval : qPochInf q (q ^ 2) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q) q (2 * n) * q ^ (n * (n + 1)) /
          qPoch (q ^ 2) (q ^ 2) n) =
      qPochInf (a * q ^ 2) (q ^ 2) *
          (∑' n : ℕ, qPoch (a * q) (q ^ 2) n * q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) -
        qPochInf (a * q) (q ^ 2) *
          (∑' n : ℕ, qPoch (a * q ^ 2) (q ^ 2) n * q ^ (2 * n ^ 2 + 3 * n + 1) /
            qPoch q q (2 * n + 1)) := by
    rw [htermL, htermF, htermS]
    change RNotes.PartII.Chapter01.Entry_1_4_16.statement a q
    exact RNotes.PartII.Chapter01.Entry_1_4_16.identity a q hsource
  exact ⟨hsumL, hsumF, hsumS, hval⟩
