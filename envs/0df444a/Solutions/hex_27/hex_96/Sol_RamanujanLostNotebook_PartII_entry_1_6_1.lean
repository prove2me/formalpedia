-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_6_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:28:58.596384+00:00
-- url     : https://prove2.me/submissions/c6b312c4-b3ad-490c-a639-5336389013c5

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_6_1`

Title: Gaussian parameter transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.1, p. 24, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_6_1.regularLocusIdentity`. `Entry_1_6_1.regularLocusIdentity` under ‖q‖<1 and `LiteralAdmissible a q` (a≠0 and (a*q;q)_n ≠ 0 for all n, equal to the node's ha0 and ha) states (a*q;q)_infty * sum b^n q^(n^2)/((q;q)_n (a*q;q)_n) = sum (-1)^n (b/a;q)_n a^n q^(n(n+1)/2)/(q;q)_n.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ 1) :
    Summable (fun n : ℕ => b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
      qPoch q q n) ∧
    qPochInf (a * q) q * (∑' n : ℕ, b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        qPoch q q n) := by
  have htermL : (fun n : ℕ => b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_1.literalLeftTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_6_1.literalLeftTerm
    rfl
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (b / a) q n * a ^ n *
      q ^ (n * (n + 1) / 2) / qPoch q q n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_1.literalRightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_6_1.literalRightTerm
    rw [RNotesQseries.triangular]
  have hden : RNotes.PartII.Chapter01.Entry_1_6_1.DenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (k + 1) = 1 := by
      have hmul : a * q ^ (k + 1) = (a * q) * q ^ k := by
        rw [pow_succ]
        ring
      rw [hmul, h]
    exact ha k h'
  have hadm : RNotes.PartII.Chapter01.Entry_1_6_1.LiteralAdmissible a q := ⟨ha0, hden⟩
  have htri_le (n : ℕ) : RNotesQseries.triangular n ≤ n ^ 2 := by
    have h2 : 2 * RNotesQseries.triangular n ≤ 2 * n ^ 2 := by
      rw [RNotesQseries.two_mul_triangular]
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  have hsumL : Summable (fun n : ℕ => b ^ n * q ^ (n ^ 2) /
      (qPoch q q n * qPoch (a * q) q n)) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (a * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) q hq hden)
    let K : ℝ := ‖b‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hterm_le (n : ℕ) : ‖b‖ ^ n * ‖q‖ ^ (n ^ 2) ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n := by
      have h1 : ‖b‖ ^ n ≤ K ^ n :=
        pow_le_pow_left₀ (norm_nonneg b) (by dsimp [K]; linarith) n
      have h2 : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ (RNotesQseries.triangular n) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le n)
      exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
    have hbase : Summable (fun n : ℕ =>
        (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖b‖ ^ n * ‖q‖ ^ n ^ 2 *
          (‖(RNotes.Upstream.finiteQPoch (a * q) q n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖)
          ≤ (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D2 * D1) :=
            mul_le_mul (hterm_le n)
              (mul_le_mul (hD2 n) (hD1 n) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have haff (n : ℕ) :
      ‖RNotes.PartII.Chapter01.Entry_1_6_1.affinePochhammer a b q n‖ ≤
        (‖a‖ + ‖b‖) ^ n := by
    unfold RNotes.PartII.Chapter01.Entry_1_6_1.affinePochhammer
    rw [norm_prod]
    calc
      (∏ j ∈ Finset.range n, ‖a - b * q ^ j‖) ≤
          ∏ j ∈ Finset.range n, (‖a‖ + ‖b‖) := by
        apply Finset.prod_le_prod
        · intro j hj
          positivity
        · intro j hj
          calc
            ‖a - b * q ^ j‖ ≤ ‖a‖ + ‖b * q ^ j‖ := norm_sub_le _ _
            _ = ‖a‖ + ‖b‖ * ‖q ^ j‖ := by rw [norm_mul]
            _ ≤ ‖a‖ + ‖b‖ * 1 := by
              gcongr
              simpa [norm_pow] using pow_le_one₀ (norm_nonneg q) hq.le
            _ = ‖a‖ + ‖b‖ := by ring
      _ = (‖a‖ + ‖b‖) ^ n := by simp
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (b / a) q n * a ^ n *
      q ^ (n * (n + 1) / 2) / qPoch q q n) := by
    rw [htermR]
    rw [show (fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_1.literalRightTerm a b q n)
        = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_1.correctedRightTerm a b q n from
      funext fun n => RNotes.PartII.Chapter01.Entry_1_6_1.literalRightTerm_eq_corrected
        a b q n ha0]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    let K : ℝ := ‖a‖ + ‖b‖
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ =>
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left C
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_6_1.correctedRightTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖RNotes.PartII.Chapter01.Entry_1_6_1.affinePochhammer a b q n‖ *
          ‖q‖ ^ RNotesQseries.triangular n *
            ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖
          ≤ K ^ n * ‖q‖ ^ RNotesQseries.triangular n * C :=
            mul_le_mul
              (mul_le_mul (haff n) (le_refl _) (pow_nonneg (norm_nonneg q) _)
                (pow_nonneg hK n))
              (hC n) (norm_nonneg _) (mul_nonneg (pow_nonneg hK n)
                (pow_nonneg (norm_nonneg q) _))
      _ = C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hval : qPochInf (a * q) q *
      (∑' n : ℕ, b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (b / a) q n * a ^ n *
        q ^ (n * (n + 1) / 2) / qPoch q q n) := by
    rw [htermL, htermR]
    change RNotes.qPochhammerInfinity (a * q) q *
        RNotes.PartII.Chapter01.Entry_1_6_1.literalLeftSeries a b q =
      RNotes.PartII.Chapter01.Entry_1_6_1.literalRightSeries a b q
    exact RNotes.PartII.Chapter01.Entry_1_6_1.regularLocusIdentity a b q hq hadm
  exact ⟨hsumL, hsumR, hval⟩
