-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_5_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:27:19.086145+00:00
-- url     : https://prove2.me/submissions/05c71120-d066-4ab0-aa53-2ada2ee73b59

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_7b.hex_ff.Def_RNotes_PartI_Chapter11_Entry_11_5_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_5_1_a`

Title: False theta identity (11.5.3).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.5.1, p. 257, eq. (11.5.3).
Follows from: `RNotes.PartI.Chapter11.Entry_11_5_1.entry_11_5_1_part01` (module `RNotes.PartI.Chapter11.Entry_11_5_1`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_5_1.part01` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.5.3).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjunct `qPoch (q ^ (n + 1)) q (n + 1) ≠ 0` and a `Summable` conjunct for the right-hand series `∑' n, (-1) ^ n * q ^ (4 * n ^ 2 + n) * (1 + q ^ (6 * n + 3))`; the rnote statement has neither.
Difference: rnote `poch` is the platform `qPoch` (same `Finset.range` product, name only).
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem entry1151a_qPoch_eq_finite (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n :=
  (RNotes.finiteQPoch_eq_prod_range a q n).symm

private theorem entry1151a_den_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) ≠ 0 := by
  apply RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ _ hq
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

private theorem entry1151a_den_inv (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (RNotes.Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1))⁻¹ =
      RNotes.Upstream.finiteQPoch q q n *
        (RNotes.Upstream.finiteQPoch q q (2 * n + 1))⁻¹ := by
  have hsplit :
      RNotes.Upstream.finiteQPoch q q (2 * n + 1) =
        RNotes.Upstream.finiteQPoch q q n *
          RNotes.Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) := by
    rw [show 2 * n + 1 = n + (n + 1) by omega,
      RNotes.finiteQPoch_add, show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  have ha : RNotes.Upstream.finiteQPoch q q n ≠ 0 := by
    apply RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ _ hq
    exact hq
  have hb := entry1151a_den_ne_zero q hq n
  rw [hsplit]
  field_simp [ha, hb] <;> ring

private theorem entry1151a_left_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n *
      q ^ (n * (n + 1) / 2) / qPoch (q ^ (n + 1)) q (n + 1)) := by
  have h2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  obtain ⟨A, hA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) (q ^ 2) h2
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq (RNotes.eulerPochhammerInfinity_ne_zero q hq)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hgeom : Summable (fun n : ℕ => (A * (B * C)) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (A * (B * C))
  apply hgeom.of_norm_bounded
  intro n
  have hn : n ≤ n * (n + 1) / 2 := by
    by_cases hz : n = 0
    · simp [hz]
    · have hm : n * 2 ≤ n * (n + 1) :=
        Nat.mul_le_mul_left n (by omega)
      omega
  have hp : ‖q‖ ^ (n * (n + 1) / 2) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
  have hd :
      ‖(RNotes.Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1))⁻¹‖ ≤ B * C := by
    rw [entry1151a_den_inv q hq n, norm_mul]
    exact mul_le_mul (hB n) (hC (2 * n + 1)) (norm_nonneg _) hB0
  simp only [entry1151a_qPoch_eq_finite, div_eq_mul_inv, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ (A * ‖q‖ ^ n) * (B * C) := by
      exact mul_le_mul
        (mul_le_mul (hA n) hp (pow_nonneg (norm_nonneg q) _) hA0)
        hd (norm_nonneg _) (mul_nonneg hA0 (pow_nonneg (norm_nonneg q) n))
    _ = (A * (B * C)) * ‖q‖ ^ n := by ring

private theorem entry1151a_right_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) *
      (1 + q ^ (6 * n + 3))) := by
  have hgeom : Summable (fun n : ℕ => (2 : ℝ) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2
  apply hgeom.of_norm_bounded
  intro n
  have hp : ‖q‖ ^ (4 * n ^ 2 + n) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hs : ‖1 + q ^ (6 * n + 3)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖q ^ (6 * n + 3)‖ := norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_pow]
        have hh : ‖q‖ ^ (6 * n + 3) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        linarith only [hh]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ‖q‖ ^ n * 2 :=
      mul_le_mul hp hs (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
    _ = 2 * ‖q‖ ^ n := by ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch (q ^ (n + 1)) q (n + 1) ≠ 0) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) * (1 + q ^ (6 * n + 3))) ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n * q ^ (n * (n + 1) / 2) / qPoch (q ^ (n + 1)) q (n + 1))
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) * (1 + q ^ (6 * n + 3))) := by
  refine ⟨?_, entry1151a_right_summable q hq, ?_⟩
  · intro n
    rw [entry1151a_qPoch_eq_finite]
    exact entry1151a_den_ne_zero q hq n
  · have he :
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n *
          q ^ (n * (n + 1) / 2) / qPoch (q ^ (n + 1)) q (n + 1)) =
          (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) *
            (1 + q ^ (6 * n + 3))) :=
      RNotes.PartI.Chapter11.Entry_11_5_1.entry_11_5_1_part01 q hq
    rw [← he]
    exact (entry1151a_left_summable q hq).hasSum
