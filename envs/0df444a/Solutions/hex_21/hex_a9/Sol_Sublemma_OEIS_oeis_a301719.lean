-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a301719
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:35.523894+00:00
-- url     : https://prove2.me/submissions/1163c603-51c4-425a-ae2d-7472812e3fff

import Mathlib
import Definitions.hex_74.hex_be.Def_Sublemma_Rem_oeis_a301719

set_option autoImplicit false

open Problem
open Filter Topology

open Problem Filter

-- `shift` and `bounds` are @Genbox's lemmas from the merged oeis-a301718 proof (same `shell`).
private theorem shift (n : ℕ) : shell (n + 6) = shell (n + 1) + 28 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change shell (n + 7) = shell (n + 2) + 28
    rw [shell, ih]
    omega

private theorem bounds (n : ℕ) : 28 * n ≤ 5 * shell n + 5 ∧ 5 * shell n ≤ 28 * n + 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
      obtain ⟨hl, hu⟩ := ih (k + 1) (by omega)
      rw [shift]
      omega

-- Summing `bounds`: 5 a(n) is within 5n + 5 of 14 n (n + 1).
private theorem sums (n : ℕ) :
    14 * n * (n + 1) ≤ 5 * a n + 5 * n + 5 ∧ 5 * a n ≤ 14 * n * (n + 1) + 5 * n + 5 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [a, Finset.sum_range_succ, ← a]
    have := bounds (n + 1)
    constructor <;> nlinarith

-- So |a(n) / (14 n² / 5) - 1| ≤ 2 / n for n ≥ 1.
theorem solution :
    Tendsto (fun n : ℕ => (a n : ℝ) / (14 * (n : ℝ) ^ 2 / 5)) atTop (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat 2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨h1, h2⟩ := sums n
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> rw [← sub_nonneg] <;> field_simp <;> rify at h1 h2 <;> nlinarith
