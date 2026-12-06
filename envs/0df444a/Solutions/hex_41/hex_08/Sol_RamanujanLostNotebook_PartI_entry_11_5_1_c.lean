-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_5_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:27:21.378487+00:00
-- url     : https://prove2.me/submissions/613b15d9-c390-4ced-9fb5-1ee06b78f7c1

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_7b.hex_ff.Def_RNotes_PartI_Chapter11_Entry_11_5_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_5_1_c`

Title: False theta identity (11.5.5).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.5.1, p. 257, eq. (11.5.5).
Follows from: `RNotes.PartI.Chapter11.Entry_11_5_1.entry_11_5_1_part03` (module `RNotes.PartI.Chapter11.Entry_11_5_1`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_5_1.part03` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.5.5). The statement layer notes that the location guide counts only two parts for this entry; the third display is nevertheless stated and proved.
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjunct `qPoch (-q) q (4 * n + 2) ≠ 0` and a `Summable` conjunct for the right-hand series `∑' n, q ^ (4 * n ^ 2 + 3 * n) * (1 - q ^ (2 * n + 1))`; the rnote statement has neither.
Difference: rnote `poch` is the platform `qPoch` (same `Finset.range` product, name only).
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem entry1151c_qPoch_eq_finite (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n :=
  (RNotes.finiteQPoch_eq_prod_range a q n).symm

private theorem entry1151c_shifted_product (q : ℂ)
    (h4 : ‖q ^ 4‖ < 1) (h6 : ‖q ^ 6‖ < 1) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ (4 * n + 6)) (q ^ 4) n =
      RNotes.Upstream.finiteQPoch (q ^ 6) (q ^ 4) (n + n) *
        (RNotes.Upstream.finiteQPoch (q ^ 6) (q ^ 4) n)⁻¹ := by
  have hparam : q ^ 6 * (q ^ 4) ^ n = q ^ (4 * n + 6) := by
    rw [← pow_mul, ← pow_add, Nat.add_comm 6 (4 * n)]
  have hsplit :
      RNotes.Upstream.finiteQPoch (q ^ 6) (q ^ 4) (n + n) =
        RNotes.Upstream.finiteQPoch (q ^ 6) (q ^ 4) n *
          RNotes.Upstream.finiteQPoch (q ^ (4 * n + 6)) (q ^ 4) n := by
    rw [RNotes.finiteQPoch_add, hparam]
  have hp := RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q ^ 6) (q ^ 4) h6 h4 n
  rw [hsplit]
  field_simp [hp] <;> ring

private theorem entry1151c_left_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n *
      qPoch (q ^ (4 * n + 6)) (q ^ 4) n * q ^ (2 * n * (n + 1)) /
      qPoch (-q) q (4 * n + 2)) := by
  have h4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  obtain ⟨A, hA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (q ^ 6) (q ^ 4) h4
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 6) (q ^ 4) h4
      (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 6) (q ^ 4) h6 h4)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) q hq
      (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q hneg hq)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hgeom : Summable (fun n : ℕ => ((A * B) * C) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ((A * B) * C)
  apply hgeom.of_norm_bounded
  intro n
  have hnum :
      ‖RNotes.Upstream.finiteQPoch (q ^ (4 * n + 6)) (q ^ 4) n‖ ≤ A * B := by
    rw [entry1151c_shifted_product q h4 h6 n, norm_mul]
    exact mul_le_mul (hA (n + n)) (hB n) (norm_nonneg _) hA0
  have hn : n ≤ 2 * n * (n + 1) := by
    nlinarith [Nat.zero_le (n * n)]
  have hp : ‖q‖ ^ (2 * n * (n + 1)) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
  simp only [entry1151c_qPoch_eq_finite, div_eq_mul_inv, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ((A * B) * ‖q‖ ^ n) * C := by
      exact mul_le_mul
        (mul_le_mul hnum hp (pow_nonneg (norm_nonneg q) _) (mul_nonneg hA0 hB0))
        (hC (4 * n + 2)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hA0 hB0) (pow_nonneg (norm_nonneg q) n))
    _ = ((A * B) * C) * ‖q‖ ^ n := by ring

private theorem entry1151c_right_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (4 * n ^ 2 + 3 * n) * (1 - q ^ (2 * n + 1))) := by
  have hgeom : Summable (fun n : ℕ => (2 : ℝ) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2
  apply hgeom.of_norm_bounded
  intro n
  have hp : ‖q‖ ^ (4 * n ^ 2 + 3 * n) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hs : ‖1 - q ^ (2 * n + 1)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * n + 1)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_pow]
        have hh : ‖q‖ ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        linarith only [hh]
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖q‖ ^ n * 2 :=
      mul_le_mul hp hs (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
    _ = 2 * ‖q‖ ^ n := by ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch (-q) q (4 * n + 2) ≠ 0) ∧
    Summable (fun n : ℕ => q ^ (4 * n ^ 2 + 3 * n) * (1 - q ^ (2 * n + 1))) ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (q ^ (4 * n + 6)) (q ^ 4) n * q ^ (2 * n * (n + 1)) / qPoch (-q) q (4 * n + 2))
      (∑' n : ℕ, q ^ (4 * n ^ 2 + 3 * n) * (1 - q ^ (2 * n + 1))) := by
  refine ⟨?_, entry1151c_right_summable q hq, ?_⟩
  · intro n
    rw [entry1151c_qPoch_eq_finite]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q
      (by simpa only [norm_neg] using hq) hq (4 * n + 2)
  · have he :
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (q ^ (4 * n + 6)) (q ^ 4) n *
          q ^ (2 * n * (n + 1)) / qPoch (-q) q (4 * n + 2)) =
          (∑' n : ℕ, q ^ (4 * n ^ 2 + 3 * n) * (1 - q ^ (2 * n + 1))) :=
      RNotes.PartI.Chapter11.Entry_11_5_1.entry_11_5_1_part03 q hq
    rw [← he]
    exact (entry1151c_left_summable q hq).hasSum
