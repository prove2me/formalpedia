-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.summable_boundaryCentralCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:27.697469+00:00
-- url     : https://prove2.me/submissions/089aee0f-38c0-4783-a3ef-05a32d204fc0

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
section
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
private lemma centralRatio_nonneg (n : ℕ) : 0 ≤ centralRatio n := by
  exact div_nonneg (by positivity) (by positivity)
private lemma centralRatio_succ (n : ℕ) :
    centralRatio (n + 1) = ((2 * n + 1 : ℝ) / (2 * (n + 1))) * centralRatio n := by
  have hrec : (n + 1 : ℝ) * Nat.centralBinom (n + 1) =
      (2 * (2 * n + 1) : ℝ) * Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  dsimp [centralRatio]
  rw [pow_succ]
  field_simp
  nlinarith
private lemma centralRatio_sq_le (n : ℕ) :
    centralRatio n ^ 2 ≤ 1 / (n + 1 : ℝ) := by
  induction n with
  | zero => norm_num [centralRatio, Nat.centralBinom_zero]
  | succ n ih =>
      rw [centralRatio_succ]
      have hn : (0 : ℝ) ≤ n := by positivity
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      calc
        (((2 * n + 1 : ℝ) / (2 * (n + 1))) * centralRatio n) ^ 2 ≤
            ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 *
              (1 / (n + 1 : ℝ)) := by
                rw [mul_pow]
                gcongr
        _ ≤ 1 / (n + 2 : ℝ) := by
              field_simp
              nlinarith [sq_nonneg (n : ℝ)]
        _ = 1 / ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
private lemma centralRatio_succ_le_inv_sqrt (n : ℕ) :
    centralRatio (n + 1) ≤ 1 / Real.sqrt (n + 1 : ℝ) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  calc
    centralRatio (n + 1) ^ 2 ≤ 1 / ((n + 1 : ℕ) + 1 : ℝ) :=
      centralRatio_sq_le (n + 1)
    _ ≤ 1 / (n + 1 : ℝ) := by
      gcongr
      norm_num
    _ = (1 / Real.sqrt (n + 1 : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hN.le]
private lemma boundaryCentralCoeff_nonneg (n : ℕ) :
    0 ≤ boundaryCentralCoeff n := by
  exact div_nonneg (centralRatio_nonneg _) (by positivity)
private lemma boundaryCentralCoeff_norm_le (n : ℕ) :
    ‖boundaryCentralCoeff n‖ ≤ 1 / (n + 1 : ℝ) ^ (3 / 2 : ℝ) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (boundaryCentralCoeff_nonneg n)]
  calc
    boundaryCentralCoeff n ≤ (1 / Real.sqrt (n + 1 : ℝ)) / (n + 1 : ℝ) := by
      dsimp [boundaryCentralCoeff]
      gcongr
      exact centralRatio_succ_le_inv_sqrt n
    _ = 1 / ((n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ)) := by
      field_simp [Real.sqrt_ne_zero'.mpr hN]
    _ = 1 / (n + 1 : ℝ) ^ (3 / 2 : ℝ) := by
      congr 1
      calc
        (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) =
            (n + 1 : ℝ) ^ (1 : ℝ) * (n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (n + 1 : ℝ) ^ ((1 : ℝ) + 1 / 2) :=
              (Real.rpow_add hN 1 (1 / 2)).symm
        _ = (n + 1 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution : Summable boundaryCentralCoeff := by
  have hp : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ (3 / 2 : ℝ)) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).2 (by norm_num)
    convert h using 1
    ext n
    rw [abs_of_pos (by positivity)]
  exact hp.of_norm_bounded boundaryCentralCoeff_norm_le
end SquareMaximality.ClosedWalk
