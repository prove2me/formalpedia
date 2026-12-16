-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:59.292707+00:00
-- url     : https://prove2.me/submissions/dae8e0df-b25d-4646-9258-27768f6b25db

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_f6.hex_b6.Def_RNotes_PartII_Chapter01_Entry_1_7_11
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_11`

Title: First Göllnitz–Gordon theta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.11, p. 36, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_11.identity`. `Entry_1_7_11.identity`: leftSeries q = psi(q^4)/ramanujanTheta q (q^7) on ‖q‖<1 (the theta denominator is proved nonzero, `theta17_ne_zero`).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) =
      thetaPsi (q ^ 4) / ramanujanTheta q (q ^ 7) := by
  have hterm : (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_11.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_7_11.leftTerm
    simp only [qPoch_eq_finiteQPoch]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) := by
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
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
    have hbase : Summable (fun n : ℕ => (C * D) * ‖q‖ ^ (n ^ 2)) :=
      hsum_sq.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    have hr : 0 ≤ ‖q‖ ^ (n ^ 2) := pow_nonneg (norm_nonneg q) _
    calc
      ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ * ‖q‖ ^ (n ^ 2) *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖
          = ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ *
              (‖q‖ ^ (n ^ 2) *
                ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖) := by ring
      _ ≤ C * (‖q‖ ^ (n ^ 2) * D) :=
            mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hD n) hr)
              (mul_nonneg hr (norm_nonneg _)) hC0
      _ = (C * D) * ‖q‖ ^ (n ^ 2) := by ring
  have hval : (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n) = thetaPsi (q ^ 4) / ramanujanTheta q (q ^ 7) := by
    rw [hterm]
    change RNotes.PartII.Chapter01.Entry_1_7_11.leftSeries q =
      thetaPsi (q ^ 4) / ramanujanTheta q (q ^ 7)
    rw [RNotes.PartII.Chapter01.Entry_1_7_11.identity q hq]
    rw [thetaPsi_eq_psi]
    rfl
  exact ⟨hsum, hval⟩
