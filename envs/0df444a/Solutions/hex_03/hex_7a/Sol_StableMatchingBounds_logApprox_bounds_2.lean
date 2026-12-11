-- Prove2me | solution 2 for StableMatchingBounds.logApprox_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:06:10.06622+00:00
-- url     : https://prove2.me/submissions/5ed89acd-d566-4fd5-b847-a6d12e5107e1

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatchingBounds


theorem solution (p : ℕ) (z : ℚ) (hz : 1 < z) :
    (logApproxLower p z : ℝ) < Real.log (z : ℝ) ∧
      Real.log (z : ℝ) < (logApproxUpper p z : ℝ) := by
  have hz' : 1 < (z : ℝ) := by exact_mod_cast hz
  let u : ℝ := ((z : ℝ) - 1) / ((z : ℝ) + 1)
  have hu : 0 < u := div_pos (by linarith) (by linarith)
  have hu' : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hSquare : u ^ 2 < 1 := by nlinarith [mul_pos hu (sub_pos.mpr hu')]
  let term (k : ℕ) : ℝ := 2 * u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
  have hSeries : HasSum term (Real.log (z : ℝ)) := by
    have hRatio : (1 + u) / (1 - u) = (z : ℝ) := by
      have hne : (z : ℝ) + 1 ≠ 0 := by linarith
      have huNe : 1 - u ≠ 0 := by linarith
      field_simp
      dsimp [u]
      field_simp
      ring
    have hLog : Real.log (1 + u) - Real.log (1 - u) = Real.log (z : ℝ) := by
      rw [← Real.log_div (by linarith) (by linarith), hRatio]
    rw [← hLog]
    have h := Real.hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos hu])
    convert h using 1 with k
    simp only [term, div_eq_mul_inv, one_mul]
    ring_nf
  have hLower : (logApproxLower p z : ℝ) = ∑ k ∈ Finset.range p, term k := by
    unfold logApproxLower
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [term, u]
    ring
  have hUpper : (logApproxUpper p z : ℝ) = (logApproxLower p z : ℝ) +
      2 * u ^ (2 * p + 1) / ((2 * (p : ℝ) + 1) * (1 - u ^ 2)) := by
    unfold logApproxUpper
    push_cast
    rfl
  have hSplit := hSeries.summable.sum_add_tsum_nat_add p
  rw [hSeries.tsum_eq, ← hLower] at hSplit
  have hTail : Summable (fun k => term (k + p)) :=
    (summable_nat_add_iff p).mpr hSeries.summable
  have hPos (k : ℕ) : 0 < term k := by
    dsimp [term]
    positivity
  let factor := 2 * u ^ (2 * p + 1) / (2 * (p : ℝ) + 1)
  have hGeometric := (hasSum_geometric_of_lt_one (sq_nonneg u) hSquare).mul_left factor
  have hNumerator (k : ℕ) :
      2 * u ^ (2 * (k + p) + 1) = 2 * u ^ (2 * p + 1) * (u ^ 2) ^ k := by
    rw [← pow_mul, mul_assoc, ← pow_add]
    congr 2
    omega
  have hTerm (k : ℕ) : term (k + p) = (2 * u ^ (2 * p + 1) * (u ^ 2) ^ k) /
      (2 * ((k : ℝ) + p) + 1) := by
    simp only [term, Nat.cast_add, hNumerator]
  have hMajor (k : ℕ) : term (k + p) ≤ factor * (u ^ 2) ^ k := by
    rw [hTerm]
    dsimp [factor]
    rw [div_mul_eq_mul_div]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hStrict : term (1 + p) < factor * (u ^ 2) ^ 1 := by
    rw [hTerm]
    dsimp [factor]
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by norm_num)
  have hTailPos : 0 < ∑' k : ℕ, term (k + p) := by
    have hZero : Summable (fun _ : ℕ => (0 : ℝ)) := summable_zero
    simpa using Summable.tsum_lt_tsum (i := 0) (fun k => (hPos (k + p)).le)
      (hPos (0 + p)) hZero hTail
  have hTailBound := Summable.tsum_lt_tsum hMajor hStrict hTail hGeometric.summable
  rw [hGeometric.tsum_eq] at hTailBound
  have hFactor : factor * (1 - u ^ 2)⁻¹ =
      2 * u ^ (2 * p + 1) / ((2 * (p : ℝ) + 1) * (1 - u ^ 2)) := by
    dsimp [factor]
    rw [div_mul_eq_mul_div, ← div_div]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  rw [hFactor] at hTailBound
  rw [hUpper, ← hSplit]
  exact ⟨lt_add_of_pos_right _ hTailPos, add_lt_add_right hTailBound _⟩
