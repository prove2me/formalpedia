-- Prove2me | solution 1 for NullConeGravity.schwarzschild_single_mode_pair_correlation
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:20:56.986983+00:00
-- url     : https://prove2.me/submissions/678a91a5-96b3-4040-bf21-a42aae6ab0a4

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real

theorem solution (t : ℝ) (ht : 0 < t) :
    let x := Real.exp (-t)
    let c := fun n : ℕ => Real.sqrt (1 - x^2) * x^n
    HasSum (fun n => c n ^ 2) 1 ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * c n * c (n+1)) (1 / (2 * Real.sinh t)) := by
  let x := Real.exp (-t)
  let c := fun n : ℕ => Real.sqrt (1 - x^2) * x^n
  change HasSum (fun n => c n ^ 2) 1 ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * c n * c (n+1)) (1 / (2 * Real.sinh t))
  have xpos : 0 < x := Real.exp_pos _
  have xlt : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have x2lt : x^2 < 1 := by nlinarith
  have nonzero : 1 - x^2 ≠ 0 := (sub_pos.mpr x2lt).ne'
  have sqroot := Real.sq_sqrt (sub_nonneg.mpr x2lt.le)
  have normalTerm (n : ℕ) : c n ^ 2 = (1 - x^2) * (x^2)^n := by
    rw [mul_pow, sqroot, ← pow_mul, ← pow_mul, Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · simp_rw [normalTerm]
    have normalized := (hasSum_geometric_of_lt_one (sq_nonneg x) x2lt).mul_left (1 - x^2)
    rwa [mul_inv_cancel₀ nonzero] at normalized
  · have series : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (x^2)^n) (1 / (1 - x^2)^2) := by
      simpa [Nat.choose_one_right] using
        (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
          (by rwa [Real.norm_of_nonneg (sq_nonneg x)] : ‖x^2‖ < 1))
    have normalizedTerm (n : ℕ) : ((n : ℝ) + 1) * c n * c (n+1) =
        ((1 - x^2) * x) * (((n : ℝ) + 1) * (x^2)^n) := by
      dsimp [c]
      rw [pow_succ x n]
      calc
        _ = Real.sqrt (1 - x^2)^2 * x * (((n : ℝ) + 1) * (x^n)^2) := by ring
        _ = _ := by rw [sqroot, ← pow_mul, ← pow_mul, Nat.mul_comm]
    simp_rw [normalizedTerm]
    have sinhRel : 2 * Real.sinh t = (1 - x^2) / x := by
      have ex : Real.exp t = x⁻¹ := by simp [x, Real.exp_neg]
      rw [Real.sinh_eq, ex]
      change 2 * ((x⁻¹ - x) / 2) = _
      field_simp [xpos.ne']
    have scale : ((1 - x^2) * x) * (1 / (1 - x^2)^2) = 1 / (2 * Real.sinh t) := by
      rw [sinhRel]
      field_simp [nonzero, xpos.ne']
    rw [← scale]
    exact series.mul_left _
