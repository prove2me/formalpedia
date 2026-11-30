-- Prove2me | solution 1 for MasulloRH.factorial_gram_negative_direction_from_32_billion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:10:23.283684+00:00
-- url     : https://prove2.me/submissions/1ed9c9c3-2377-4039-9ad8-0b0e752cb4f8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2d.hex_e2.Thm_MasulloRH_factorial_grid_advances_at_first_failed_tail_test
import Theorems.hex_f2.hex_5f.Thm_MasulloRH_each_fixed_factorial_grid_eventually_fails
import Theorems.hex_48.hex_1e.Thm_MasulloRH_unit_gaussian_approximation_iff_shifted_gram_indefinite
import Theorems.hex_59.hex_f0.Thm_MasulloRH_expanding_gaussian_window_energy_monotone
import Mathlib.Data.Nat.Find

open MasulloRH MasulloRH.FixedGaussianTest MasulloRH.GaussianApproximation
open MasulloRH.RationalThetaGrid

private theorem edges (k : ℕ) : 0 < fullCenter k - fullWidth k ∧
    fullCenter k + fullWidth k < 1 := by
  have hl : fullCenter k - fullWidth k = left k := by unfold fullCenter fullWidth; ring
  have hr : fullCenter k + fullWidth k = upper k := by unfold fullCenter fullWidth; ring
  rw [hl, hr]
  exact ⟨by unfold left; positivity,
    max_lt (by norm_num [right]) (sub_lt_self _ (by positivity))⟩

private theorem passes_of_le {i j n : ℕ} (hij : i ≤ j) (h : passes j n) : passes i n := by
  have edgej := edges (j + 1)
  have edgei := edges (i + 1)
  obtain ⟨a, ha⟩ :=
    (unit_gaussian_approximation_iff_shifted_gram_indefinite _ _ _ edgej.1 edgej.2 _ _).2 h
  apply (unit_gaussian_approximation_iff_shifted_gram_indefinite _ _ _ edgei.1 edgei.2 _ _).1
  refine ⟨a, ?_⟩
  have ht : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    linarith
  exact ((expanding_gaussian_window_energy_monotone (fun k => asComplex (a k))
    (fun k => (mesh n k : ℝ)) (Nat.succ_le_succ hij)).trans_lt ha).trans_le ht

private theorem failure_exists (n : ℕ) :
    ∃ j : ℕ, 32000000000 ≤ j ∧ ¬ passes j n := by
  obtain ⟨J, hJ⟩ := each_fixed_factorial_grid_eventually_fails n
  exact ⟨max 32000000000 J, le_max_left _ _, hJ _ (le_max_right _ _) n le_rfl⟩

private noncomputable def firstFailure (n : ℕ) : ℕ := by
  classical
  exact Nat.find (failure_exists n)

private theorem fails_at_first (n : ℕ) :
    32000000000 ≤ firstFailure n ∧ ¬ passes (firstFailure n) n := by
  classical
  exact Nat.find_spec (failure_exists n)

private theorem passes_before_first (n j : ℕ) (hj : 32000000000 ≤ j)
    (hlt : j < firstFailure n) : passes j n := by
  classical
  by_contra h
  exact (not_le_of_gt hlt) (Nat.find_min' (failure_exists n) ⟨hj, h⟩)

private theorem advance {n : ℕ} (hn : 4 ≤ n) :
    ∃ m : ℕ, 4 ≤ m ∧ firstFailure n < firstFailure m := by
  have hf := fails_at_first n
  obtain ⟨m, hmn, hm⟩ := factorial_grid_advances_at_first_failed_tail_test n hn
    (firstFailure n) hf.1 hf.2 (passes_before_first n)
  refine ⟨m, hn.trans hmn.le, ?_⟩
  apply lt_of_not_ge
  intro h
  exact (fails_at_first m).2 (passes_of_le h hm)

theorem solution : ∀ j : ℕ, 32000000000 ≤ j → ∃ n : ℕ, passes j n := by
  have unbounded : ∀ k : ℕ, ∃ n : ℕ, 4 ≤ n ∧ k ≤ firstFailure n := by
    intro k
    induction k with
    | zero => exact ⟨4, le_rfl, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn, hk⟩ := ih
      obtain ⟨m, hm, hlt⟩ := advance hn
      exact ⟨m, hm, Nat.succ_le_of_lt (hk.trans_lt hlt)⟩
  intro j hj
  obtain ⟨n, _, h⟩ := unbounded (j + 1)
  exact ⟨n, passes_before_first n j hj (Nat.lt_of_succ_le h)⟩
