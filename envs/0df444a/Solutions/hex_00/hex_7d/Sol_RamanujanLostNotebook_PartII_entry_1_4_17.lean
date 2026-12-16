-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_17
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:52:43.846144+00:00
-- url     : https://prove2.me/submissions/b6130ee5-e2ea-438e-ba15-ff1c0f296a93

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
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_17`

Title: Symmetry with an integer denominator dilation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.17, p. 22, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_17.regularLocusSymmetry`. `Entry_1_4_17.regularLocusSymmetry` for 0<h, ‖q‖<1 and finite-denominator admissibility of both parameters states literalExpression a b q h = literalExpression b a q h, i.e. (-a*q;q)_infty sum b^m ... = (-b*q;q)_infty sum a^m ..., the node's equality. The node's ha, hb (a*q^(j+1) ≠ -1) give `DenominatorAdmissible a q h` since every finite prefix of (-a*q;q)_(h*m) is a product of factors 1
+ a*q^(j+1).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: The `0<n` of the node is the `0<h` in rnote's `printedDomain h q`.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). No standalone summability lemmas (only `doubleTerm_summable`).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (n : ℕ) (hq : ‖q‖ < 1) (hn : 0 < n)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ -1) (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ -1) :
    Summable (fun m : ℕ =>
      b ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-a * q) q (n * m))) ∧
    Summable (fun m : ℕ =>
      a ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-b * q) q (n * m))) ∧
    qPochInf (-a * q) q *
        (∑' m : ℕ, b ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-a * q) q (n * m))) =
      qPochInf (-b * q) q *
        (∑' m : ℕ, a ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-b * q) q (n * m))) := by
  have htermL : (fun m : ℕ => b ^ m * q ^ (m * (m + 1) / 2) /
      (qPoch q q m * qPoch (-a * q) q (n * m)))
      = fun m : ℕ => RNotes.PartII.Chapter01.Entry_1_4_17.literalTerm a b q n m := by
    funext m
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_17.literalTerm
    rw [RNotesQseries.triangular]
  have htermR : (fun m : ℕ => a ^ m * q ^ (m * (m + 1) / 2) /
      (qPoch q q m * qPoch (-b * q) q (n * m)))
      = fun m : ℕ => RNotes.PartII.Chapter01.Entry_1_4_17.literalTerm b a q n m := by
    funext m
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_17.literalTerm
    rw [RNotesQseries.triangular]
  have hfinA : ∀ k : ℕ, RNotes.Upstream.finiteQPoch (-a * q) q k ≠ 0 := by
    intro k
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro j
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (j + 1) = -1 := by
      have hmul : a * q ^ (j + 1) = -((-a * q) * q ^ j) := by
        rw [pow_succ]
        ring
      rw [hmul, h]
    exact ha j h'
  have hdenA : RNotes.PartII.Chapter01.Entry_1_4_17.DenominatorAdmissible a q n :=
    fun m => hfinA (n * m)
  have hfinB : ∀ k : ℕ, RNotes.Upstream.finiteQPoch (-b * q) q k ≠ 0 := by
    intro k
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro j
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : b * q ^ (j + 1) = -1 := by
      have hmul : b * q ^ (j + 1) = -((-b * q) * q ^ j) := by
        rw [pow_succ]
        ring
      rw [hmul, h]
    exact hb j h'
  have hdenB : RNotes.PartII.Chapter01.Entry_1_4_17.DenominatorAdmissible b q n :=
    fun m => hfinB (n * m)
  have hsumL : Summable (fun m : ℕ => b ^ m * q ^ (m * (m + 1) / 2) /
      (qPoch q q m * qPoch (-a * q) q (n * m))) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-a * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-a * q) q hq hfinA)
    let K : ℝ := ‖b‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbase0 : Summable (fun m : ℕ =>
        K ^ m * ‖q‖ ^ RNotesQseries.triangular m) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun m => by simp only [norm_pow]
    have hterm_le (m : ℕ) : ‖b‖ ^ m * ‖q‖ ^ (RNotesQseries.triangular m) ≤
        K ^ m * ‖q‖ ^ RNotesQseries.triangular m :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg b) (by dsimp [K]; linarith) m)
        (pow_nonneg (norm_nonneg q) _)
    have hbase : Summable (fun m : ℕ =>
        (D1 * D2) * (K ^ m * ‖q‖ ^ RNotesQseries.triangular m)) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro m
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖b‖ ^ m * ‖q‖ ^ RNotesQseries.triangular m *
          (‖(RNotes.Upstream.finiteQPoch (-a * q) q (n * m))⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch q q m)⁻¹‖)
          ≤ (K ^ m * ‖q‖ ^ RNotesQseries.triangular m) * (D2 * D1) :=
            mul_le_mul (hterm_le m)
              (mul_le_mul (hD2 (n * m)) (hD1 m) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK m) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K ^ m * ‖q‖ ^ RNotesQseries.triangular m) := by ring
  have hsumR : Summable (fun m : ℕ => a ^ m * q ^ (m * (m + 1) / 2) /
      (qPoch q q m * qPoch (-b * q) q (n * m))) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-b * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-b * q) q hq hfinB)
    let K : ℝ := ‖a‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbase0 : Summable (fun m : ℕ =>
        K ^ m * ‖q‖ ^ RNotesQseries.triangular m) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun m => by simp only [norm_pow]
    have hterm_le (m : ℕ) : ‖a‖ ^ m * ‖q‖ ^ (RNotesQseries.triangular m) ≤
        K ^ m * ‖q‖ ^ RNotesQseries.triangular m :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg a) (by dsimp [K]; linarith) m)
        (pow_nonneg (norm_nonneg q) _)
    have hbase : Summable (fun m : ℕ =>
        (D1 * D2) * (K ^ m * ‖q‖ ^ RNotesQseries.triangular m)) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro m
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖a‖ ^ m * ‖q‖ ^ RNotesQseries.triangular m *
          (‖(RNotes.Upstream.finiteQPoch (-b * q) q (n * m))⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch q q m)⁻¹‖)
          ≤ (K ^ m * ‖q‖ ^ RNotesQseries.triangular m) * (D2 * D1) :=
            mul_le_mul (hterm_le m)
              (mul_le_mul (hD2 (n * m)) (hD1 m) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK m) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K ^ m * ‖q‖ ^ RNotesQseries.triangular m) := by ring
  have hdomain : RNotes.PartII.Chapter01.Entry_1_4_17.printedDomain n q :=
    ⟨hn, hq⟩
  have hval : qPochInf (-a * q) q *
        (∑' m : ℕ, b ^ m * q ^ (m * (m + 1) / 2) /
          (qPoch q q m * qPoch (-a * q) q (n * m))) =
      qPochInf (-b * q) q *
        (∑' m : ℕ, a ^ m * q ^ (m * (m + 1) / 2) /
          (qPoch q q m * qPoch (-b * q) q (n * m))) := by
    rw [htermL, htermR]
    change RNotes.qPochhammerInfinity (-a * q) q *
        RNotes.PartII.Chapter01.Entry_1_4_17.literalSeries a b q n =
      RNotes.qPochhammerInfinity (-b * q) q *
        RNotes.PartII.Chapter01.Entry_1_4_17.literalSeries b a q n
    simpa [RNotes.PartII.Chapter01.Entry_1_4_17.literalStatement,
      RNotes.PartII.Chapter01.Entry_1_4_17.literalExpression] using
      RNotes.PartII.Chapter01.Entry_1_4_17.regularLocusSymmetry a b q n
        hdomain hdenA hdenB
  exact ⟨hsumL, hsumR, hval⟩
