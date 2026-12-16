-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:44.782177+00:00
-- url     : https://prove2.me/submissions/f015b2c7-3fea-4a59-9bb0-b67cbfb7f700

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_2c.hex_1b.Def_RNotes_PartII_Chapter01_Entry_1_4_14
import Definitions.hex_f7.hex_26.Def_RNotes_PartII_Chapter01_Entry_1_7_1
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_1`

Title: Partial-theta and product-weighted series equality.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.1, p. 28, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_1.regularLocusIdentity`. `Entry_1_7_1.regularLocusIdentity` under ‖q‖<1 and (-a*q;q)_n ≠ 0 for all n (the node's ha) states firstLeftSeries + secondLeftSeries = (-a*q;q)_infty/(q;q^2)_infty * literalRightSeries, the node's equation.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). Only auxiliary summability lemmas are standalone.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => qPoch (-a) q (2 * n + 1) * q ^ (2 * n + 1) / qPoch q (q ^ 2) (n + 1)) ∧
    Summable (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2)) ∧
    Summable (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q) q n) ∧
    (∑' n : ℕ, qPoch (-a) q (2 * n + 1) * q ^ (2 * n + 1) / qPoch q (q ^ 2) (n + 1)) +
        (∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1) / 2)) =
      qPochInf (-a * q) q / qPochInf q (q ^ 2) *
        (∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q) q n) := by
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have hterm1 : (fun n : ℕ => qPoch (-a) q (2 * n + 1) * q ^ (2 * n + 1) /
      qPoch q (q ^ 2) (n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_1.firstLeftTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_1.firstLeftTerm
    rfl
  have hterm2 : (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_1.secondLeftTerm a q n := by
    funext n
    simp only [RNotes.PartII.Chapter01.Entry_1_7_1.secondLeftTerm,
      RNotesQseries.triangular]
  have hterm3 : (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q) q n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_1.literalRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_1.literalRightTerm
    rw [RNotesQseries.triangular]
  have hden : RNotes.PartII.Chapter01.Entry_1_7_1.DenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (k + 1) = -1 := by
      have hmul : a * q ^ (k + 1) = -((-a * q) * q ^ k) := by
        rw [pow_succ]
        ring
      rw [hmul, h]
    exact ha k h'
  have hsum1 : Summable (fun n : ℕ => qPoch (-a) q (2 * n + 1) * q ^ (2 * n + 1) /
      qPoch q (q ^ 2) (n + 1)) := by
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-a) q hq
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hgeom : Summable (fun n : ℕ => ‖q‖ ^ (2 * n + 1)) :=
      Summable.of_nonneg_of_le (fun n => pow_nonneg (norm_nonneg q) _)
        (fun n => pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hbase : Summable (fun n : ℕ => (C * D) * ‖q‖ ^ (2 * n + 1)) :=
      hgeom.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      ‖RNotes.Upstream.finiteQPoch (-a) q (2 * n + 1)‖ * ‖q‖ ^ (2 * n + 1) *
          ‖(RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖
          ≤ C * ‖q‖ ^ (2 * n + 1) * D :=
            mul_le_mul
              (mul_le_mul (hC _) (le_refl _) (pow_nonneg (norm_nonneg q) _) hC0)
              (hD (n + 1)) (norm_nonneg _)
              (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
      _ = (C * D) * ‖q‖ ^ (2 * n + 1) := by ring
  have hsum2 : Summable (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2)) := by
    rw [hterm2]
    exact RNotes.PartII.Chapter01.Entry_1_7_1.secondLeftTerm_summable a q hq
  have hsum3 : Summable (fun n : ℕ => (-a) ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (-a * q) q n) := by
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-a * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-a * q) q hq hden)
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
        D * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left D
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow,
      norm_neg, norm_one]
    calc
      ‖a‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
          ‖(RNotes.Upstream.finiteQPoch (-a * q) q n)⁻¹‖
          ≤ (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
            mul_le_mul (hterm_le n) (hD n) (norm_nonneg _)
              (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg q) _))
      _ = D * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hval : (∑' n : ℕ, qPoch (-a) q (2 * n + 1) * q ^ (2 * n + 1) /
        qPoch q (q ^ 2) (n + 1)) +
        (∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1) / 2)) =
      qPochInf (-a * q) q / qPochInf q (q ^ 2) *
        (∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q) q n) := by
    rw [hterm1, hterm2, hterm3]
    change RNotes.PartII.Chapter01.Entry_1_7_1.firstLeftSeries a q +
        RNotes.PartII.Chapter01.Entry_1_7_1.secondLeftSeries a q =
      RNotes.qPochhammerInfinity (-a * q) q /
        RNotes.qPochhammerInfinity q (q ^ 2) *
          RNotes.PartII.Chapter01.Entry_1_7_1.literalRightSeries a q
    exact RNotes.PartII.Chapter01.Entry_1_7_1.regularLocusIdentity a q hq hden
  exact ⟨hsum1, hsum2, hsum3, hval⟩
