-- Prove2me | solution 1 for BiasVarianceMinimax.mse_weighted_bias_variance
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:59:51.927934+00:00
-- url     : https://prove2.me/submissions/7fe2c848-ff14-4565-bdb1-a41d8e515f36

import Mathlib
import Definitions.hex_2b.hex_b9.Def_BiasVarianceMinimax_mseWeighted

open MeasureTheory ProbabilityTheory

theorem solution {q₁ q₂ : ℝ} (M : BiasVarianceMinimax.SimulationOutput q₁ q₂) (n₀ : ℕ)
    (dTilde : ℝ) (hdTilde : 0 < dTilde) (n : ℕ) (w : Fin n → ℝ) :
    BiasVarianceMinimax.mseWeighted M n₀ dTilde n w =
      ((∑ j, w j - 1) * M.θ + ∑ j, w j * M.bias (BiasVarianceMinimax.deltaGrid q₁ q₂ n₀ dTilde j)) ^ 2
        + ∑ j, w j ^ 2 * variance id (M.law (BiasVarianceMinimax.deltaGrid q₁ q₂ n₀ dTilde j)) := by
  set ν : Fin n → Measure ℝ := fun j => M.law (BiasVarianceMinimax.deltaGrid q₁ q₂ n₀ dTilde j)
    with hν
  have hpos : ∀ j : Fin n, 0 < BiasVarianceMinimax.deltaGrid q₁ q₂ n₀ dTilde j := by
    intro j
    unfold BiasVarianceMinimax.deltaGrid BiasVarianceMinimax.runPoint
    exact mul_pos hdTilde (Real.rpow_pos_of_pos (by positivity) _)
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j => M.isProbabilityMeasure _ (hpos j)
  have hL : ∀ j, MemLp id 2 (ν j) := fun j => M.memLp _ (hpos j)
  set μ := Measure.pi ν
  have hXj : ∀ j, MemLp (fun t : ℝ => w j * t) 2 (ν j) := fun j => (hL j).const_mul (w j)
  have hZ : (fun x : Fin n → ℝ => ∑ j, w j * x j) = ∑ i, fun ω : Fin n → ℝ => w i * ω i := by
    ext x; simp
  have hZL : MemLp (fun x : Fin n → ℝ => ∑ j, w j * x j) 2 μ := by
    rw [hZ]
    exact memLp_finsetSum' _ fun i _ =>
      (hXj i).comp_measurePreserving (measurePreserving_eval _ i)
  have hYL : MemLp (fun x : Fin n → ℝ => ∑ j, w j * x j - M.θ) 2 μ := hZL.sub (memLp_const _)
  have hvar := variance_eq_sub hYL
  have hvarY : variance (fun x : Fin n → ℝ => ∑ j, w j * x j - M.θ) μ
      = ∑ j, w j ^ 2 * variance id (ν j) := by
    rw [variance_sub_const hZL.aestronglyMeasurable, hZ,
      variance_sum_pi (X := fun i (t : ℝ) => w i * t) hXj]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact variance_const_mul (w j) id (ν j)
  have hint : ∀ j, ∫ x, x j ∂μ = ∫ t, t ∂(ν j) := by
    intro j
    have h := integral_map (μ := μ) (measurable_pi_apply j).aemeasurable
      (f := fun t : ℝ => t) aestronglyMeasurable_id
    rw [(measurePreserving_eval ν j).map_eq] at h
    exact h.symm
  have hmean : ∫ x, (∑ j, w j * x j - M.θ) ∂μ = ∑ j, w j * ∫ t, t ∂(ν j) - M.θ := by
    rw [integral_sub (hZL.integrable one_le_two) (integrable_const _), integral_const,
      integral_finsetSum]
    · simp [integral_const_mul, hint]
    · intro j _
      exact (((hL j).comp_measurePreserving (measurePreserving_eval _ j)).integrable
        one_le_two).const_mul (w j)
  unfold BiasVarianceMinimax.mseWeighted
  change ∫ x, (∑ j, w j * x j - M.θ) ^ 2 ∂μ = _
  have : ∫ x, (∑ j, w j * x j - M.θ) ^ 2 ∂μ
      = variance (fun x : Fin n → ℝ => ∑ j, w j * x j - M.θ) μ
        + (∫ x, (∑ j, w j * x j - M.θ) ∂μ) ^ 2 := by
    rw [hvar]; simp [Pi.pow_apply]
  rw [this, hvarY, hmean]
  simp only [BiasVarianceMinimax.SimulationOutput.bias, ν]
  have : ∑ j, w j * ((∫ x, x ∂M.law (BiasVarianceMinimax.deltaGrid q₁ q₂ n₀ dTilde j)) - M.θ)
      = ∑ j, w j * (∫ x, x ∂M.law (BiasVarianceMinimax.deltaGrid q₁ q₂ n₀ dTilde j))
        - (∑ j, w j) * M.θ := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; congr 1; ext j; ring
  rw [this]; ring
