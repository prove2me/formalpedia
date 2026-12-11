-- Prove2me | solution 1 for StableMatchingBounds.logApprox_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:42:58.35502+00:00
-- url     : https://prove2.me/submissions/4aa17b19-1dea-4e59-b9c8-53c8be8c9a9f

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
open StableMatchingBounds

theorem solution (p : ℕ) (z : ℚ) (hz : 1 < z) :
    (logApproxLower p z : ℝ) < Real.log (z : ℝ) ∧
      Real.log (z : ℝ) < (logApproxUpper p z : ℝ) := by
  set u : ℝ := ((z : ℝ) - 1) / ((z : ℝ) + 1) with hu
  have hz' : (1:ℝ) < z := by exact_mod_cast hz
  have hu0 : 0 < u := by rw [hu]; apply div_pos <;> linarith
  have hu1 : u < 1 := by rw [hu, div_lt_one (by linarith)]; linarith
  have hlog : Real.log z = Real.log (1 + u) - Real.log (1 - u) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    rw [hu]; field_simp; ring
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := u) (by rw [abs_of_pos hu0]; exact hu1)
  rw [← hlog] at hs
  set a : ℕ → ℝ := fun k => 2 * (1 / (2 * (k:ℝ) + 1)) * u ^ (2 * k + 1) with ha
  have hapos : ∀ k, 0 < a k := fun k => by rw [ha]; positivity
  have hL : (logApproxLower p z : ℝ) = ∑ r ∈ Finset.range p, a r := by
    simp only [logApproxLower]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [ha]; simp only [hu]; ring
  have hU : (logApproxUpper p z : ℝ) = (∑ r ∈ Finset.range p, a r) + 2 * u ^ (2 * p + 1) / ((2 * (p:ℝ) + 1) * (1 - u ^ 2)) := by
    simp only [logApproxUpper]
    rw [← hL]; push_cast; simp only [hu]
  constructor
  · rw [hL]
    calc ∑ r ∈ Finset.range p, a r < ∑ r ∈ Finset.range (p+1), a r := by
          rw [Finset.sum_range_succ]; linarith [hapos p]
      _ ≤ _ := sum_le_hasSum _ (fun i _ => (hapos i).le) hs
  · rw [hU]
    have ht := (hasSum_nat_add_iff' p).mpr hs
    set g : ℕ → ℝ := fun k => 2 * u ^ (2 * p + 1) / (2 * (p:ℝ) + 1) * (u ^ 2) ^ k with hg
    have hu2 : u ^ 2 < 1 := by nlinarith
    have hgs : HasSum g (2 * u ^ (2 * p + 1) / (2 * (p:ℝ) + 1) * (1 - u ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hu2).mul_left _
    have hlt := hasSum_lt (f := fun k => a (k + p)) (g := g) (i := 1) ?_ ?_ ht hgs
    · have e : 2 * u ^ (2 * p + 1) / (2 * (p:ℝ) + 1) * (1 - u ^ 2)⁻¹ = 2 * u ^ (2 * p + 1) / ((2 * (p:ℝ) + 1) * (1 - u ^ 2)) := by
        field_simp
      linarith
    · intro k
      simp only [ha, hg]
      have : (2 * ((k + p : ℕ):ℝ) + 1) ≥ 2 * (p:ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have e : u ^ (2 * (k + p) + 1) = u ^ (2 * p + 1) * (u ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [e]
      have h1 : 1 / (2 * ((k + p : ℕ):ℝ) + 1) ≤ 1 / (2 * (p:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) this
      have h2 : 0 ≤ u ^ (2 * p + 1) * (u ^ 2) ^ k := by positivity
      calc 2 * (1 / (2 * ((k + p : ℕ):ℝ) + 1)) * (u ^ (2 * p + 1) * (u ^ 2) ^ k)
          ≤ 2 * (1 / (2 * (p:ℝ) + 1)) * (u ^ (2 * p + 1) * (u ^ 2) ^ k) := by gcongr
        _ = _ := by ring
    · simp only [ha, hg]
      have e : u ^ (2 * (1 + p) + 1) = u ^ (2 * p + 1) * (u ^ 2) ^ 1 := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [e]
      have : (2 * (p:ℝ) + 1) < 2 * ((1 + p : ℕ):ℝ) + 1 := by push_cast; linarith
      have h1 : 1 / (2 * ((1 + p : ℕ):ℝ) + 1) < 1 / (2 * (p:ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) this
      have h2 : 0 < u ^ (2 * p + 1) * (u ^ 2) ^ 1 := by positivity
      calc 2 * (1 / (2 * ((1 + p : ℕ):ℝ) + 1)) * (u ^ (2 * p + 1) * (u ^ 2) ^ 1)
          < 2 * (1 / (2 * (p:ℝ) + 1)) * (u ^ (2 * p + 1) * (u ^ 2) ^ 1) := by gcongr
        _ = _ := by ring
