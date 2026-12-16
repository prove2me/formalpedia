-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:53.048911+00:00
-- url     : https://prove2.me/submissions/4f089809-79f9-47b1-a41c-53ffdaff79d8

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_92.hex_0e.Def_RNotes_PartII_Chapter01_Entry_1_7_10
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_10`

Title: Reciprocal triangular theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.10, p. 36, eq. (1.7.18).
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_10.identity`. `Entry_1_7_10.identity`: leftSeries q = 1/psi q on ‖q‖<1 (psi q = sum q^(triangular n) = platform `thetaPsi q`).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n ^ 2) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
        qPoch (q ^ 2) (q ^ 2) n ^ 2) =
      1 / thetaPsi q := by
  have hterm : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n ^ 2)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_10.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_7_10.leftTerm
    simp only [qPoch_eq_finiteQPoch]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n ^ 2) := by
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hsum_sq : Summable (fun n : ℕ => ‖q‖ ^ (n ^ 2)) := by
      have hmax : Summable (fun n : ℕ => max 1 ‖q‖ * ‖q‖ ^ n) :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (max 1 ‖q‖)
      refine Summable.of_nonneg_of_le ?_ ?_ hmax
      · intro n
        positivity
      · intro n
        have hn_sq : n ≤ n ^ 2 := by nlinarith
        calc
          ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n := pow_le_pow_of_le_one (norm_nonneg q) hq.le hn_sq
          _ ≤ max 1 ‖q‖ * ‖q‖ ^ n := by
                have hmax1 : (1 : ℝ) ≤ max 1 ‖q‖ := le_max_left _ _
                have hp : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg q) n
                calc
                  ‖q‖ ^ n = 1 * ‖q‖ ^ n := by ring
                  _ ≤ max 1 ‖q‖ * ‖q‖ ^ n := mul_le_mul_of_nonneg_right hmax1 hp
    have hbase : Summable (fun n : ℕ => (C * D ^ 2) * ‖q‖ ^ (n ^ 2)) :=
      hsum_sq.mul_left (C * D ^ 2)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    have hxr : ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hD n) 2
    have hr : 0 ≤ ‖q‖ ^ (n ^ 2) := pow_nonneg (norm_nonneg q) _
    calc
      ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ * ‖q‖ ^ (n ^ 2) *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ^ 2)⁻¹‖
          = ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ * ‖q‖ ^ (n ^ 2) *
              ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ^ 2 := by
            rw [← inv_pow, norm_pow]
      _ ≤ C * ‖q‖ ^ (n ^ 2) * D ^ 2 := by
            have h1 : ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ * ‖q‖ ^ (n ^ 2) ≤
                C * ‖q‖ ^ (n ^ 2) := mul_le_mul_of_nonneg_right (hC n) hr
            exact mul_le_mul h1 hxr (pow_nonneg (norm_nonneg _) 2) (mul_nonneg hC0 hr)
      _ = (C * D ^ 2) * ‖q‖ ^ (n ^ 2) := by ring
  have hval : (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n ^ 2) = 1 / thetaPsi q := by
    rw [hterm]
    change RNotes.PartII.Chapter01.Entry_1_7_10.leftSeries q = 1 / thetaPsi q
    rw [RNotes.PartII.Chapter01.Entry_1_7_10.identity q hq]
    rw [← thetaPsi_eq_psi]
  exact ⟨hsum, hval⟩
