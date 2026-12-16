-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_19_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:30:49.656909+00:00
-- url     : https://prove2.me/submissions/561b7a62-80d8-4f70-8385-f466cf859ceb

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_a0.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_4_17
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_19_symmetry`

Title: Symmetry of the product-weighted Gaussian G series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Equation after Entry 1.7.19, p. 41, unnumbered symmetry consequence.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_17.regularLocusSymmetry`. The symmetry is Entry 1.4.17 at h=1: `Entry_1_4_17.regularLocusSymmetry a b q 1` gives (-a*q;q)_infty * sum b^m q^(tri m)/((q;q)_m (-a*q;q)_(1*m)) = (-b*q;q)_infty * sum a^m q^(tri m)/((q;q)_m (-b*q;q)_(1*m)); swapping sides gives the node. No theorem with this name in `Entry_1_7_19.lean`, which contains only the coefficient-weighting identity.
Difference: Found in a different entry file (Entry_1_4_17, h=1); denominators (-a*q;q)_(1*m) vs (-a*q;q)_m.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (-(b * q)) q n)) ∧
    Summable (fun n : ℕ => b ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (-(a * q)) q n)) ∧
    qPochInf (-(b * q)) q *
        (∑' n : ℕ, a ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (-(b * q)) q n)) =
      qPochInf (-(a * q)) q *
        (∑' n : ℕ, b ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (-(a * q)) q n)) := by
  have hargA : (-(a * q) : ℂ) = -a * q := by ring
  have hargB : (-(b * q) : ℂ) = -b * q := by ring
  have htermL : (fun n : ℕ => a ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (-(b * q)) q n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_17.literalTerm b a q 1 n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_17.literalTerm
    rw [RNotesQseries.triangular, one_mul, hargB]
  have htermR : (fun n : ℕ => b ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (-(a * q)) q n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_17.literalTerm a b q 1 n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_17.literalTerm
    rw [RNotesQseries.triangular, one_mul, hargA]
  have hdenA : RNotes.PartII.Chapter01.Entry_1_4_17.DenominatorAdmissible b q 1 := by
    intro m
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : 1 + b * q ^ (k + 1) = 0 := by
      have hmul : b * q ^ (k + 1) = -((-b * q) * q ^ k) := by
        rw [pow_succ]
        ring
      rw [hmul, h]
      ring
    exact hb k h'
  have hfinA : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-b * q) q n ≠ 0 :=
    fun n => by simpa using hdenA n
  have hdenB : RNotes.PartII.Chapter01.Entry_1_4_17.DenominatorAdmissible a q 1 := by
    intro m
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : 1 + a * q ^ (k + 1) = 0 := by
      have hmul : a * q ^ (k + 1) = -((-a * q) * q ^ k) := by
        rw [pow_succ]
        ring
      rw [hmul, h]
      ring
    exact ha k h'
  have hfinB : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-a * q) q n ≠ 0 :=
    fun n => by simpa using hdenB n
  have hsumL : Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (-(b * q)) q n)) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-b * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-b * q) q hq hfinA)
    let K : ℝ := ‖a‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hterm_le (n : ℕ) : ‖a‖ ^ n * ‖q‖ ^ (RNotesQseries.triangular n) ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg a) (by dsimp [K]; linarith) n)
        (pow_nonneg (norm_nonneg q) _)
    have hbase : Summable (fun n : ℕ =>
        (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch]
    rw [hargB]
    simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖a‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
          (‖(RNotes.Upstream.finiteQPoch (-b * q) q n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖)
          ≤ (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D2 * D1) :=
            mul_le_mul (hterm_le n)
              (mul_le_mul (hD2 n) (hD1 n) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hsumR : Summable (fun n : ℕ => b ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (-(a * q)) q n)) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-a * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-a * q) q hq hfinB)
    let K : ℝ := ‖b‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hterm_le (n : ℕ) : ‖b‖ ^ n * ‖q‖ ^ (RNotesQseries.triangular n) ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg b) (by dsimp [K]; linarith) n)
        (pow_nonneg (norm_nonneg q) _)
    have hbase : Summable (fun n : ℕ =>
        (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch]
    rw [hargA]
    simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖b‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
          (‖(RNotes.Upstream.finiteQPoch (-a * q) q n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖)
          ≤ (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D2 * D1) :=
            mul_le_mul (hterm_le n)
              (mul_le_mul (hD2 n) (hD1 n) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hdomain : RNotes.PartII.Chapter01.Entry_1_4_17.printedDomain 1 q :=
    ⟨by norm_num, hq⟩
  have hval : qPochInf (-(b * q)) q *
        (∑' n : ℕ, a ^ n * q ^ (n * (n + 1) / 2) /
          (qPoch q q n * qPoch (-(b * q)) q n)) =
      qPochInf (-(a * q)) q *
        (∑' n : ℕ, b ^ n * q ^ (n * (n + 1) / 2) /
          (qPoch q q n * qPoch (-(a * q)) q n)) := by
    rw [htermL, htermR]
    change RNotes.qPochhammerInfinity (-(b * q)) q *
        RNotes.PartII.Chapter01.Entry_1_4_17.literalSeries b a q 1 =
      RNotes.qPochhammerInfinity (-(a * q)) q *
        RNotes.PartII.Chapter01.Entry_1_4_17.literalSeries a b q 1
    simpa [RNotes.PartII.Chapter01.Entry_1_4_17.literalStatement,
      RNotes.PartII.Chapter01.Entry_1_4_17.literalExpression] using
      RNotes.PartII.Chapter01.Entry_1_4_17.regularLocusSymmetry b a q 1
        hdomain hdenA hdenB
  exact ⟨hsumL, hsumR, hval⟩
