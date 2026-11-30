-- Prove2me | solution 1 for chernoff_bound_subGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:04:03.501389+00:00
-- url     : https://prove2.me/submissions/289b6be3-1360-4b25-9a3b-43a166a31172

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Theorems.hex_78.hex_4f.Thm_chernoff_bound_cgf

set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u)
    (h_sgb : ∀ t : ℝ, ProbabilityTheory.cgf X μ t ≤ t^2 * σ^2 / 2)
    (h_int : ∀ t : ℝ, Integrable (fun ω => exp (t * X ω)) μ) :
    (μ {ω | u ≤ X ω}).toReal ≤ exp (-u^2 / (2 * σ^2)) := by
  -- Choose optimal t = u/σ²
  set t_opt := u / σ^2 with ht_def
  have ht_pos : 0 < t_opt := div_pos hu (sq_pos_of_pos hσ)
  have ht_nonneg : 0 ≤ t_opt := le_of_lt ht_pos
  -- Apply Chernoff bound
  have h1 : (μ {ω | u ≤ X ω}).toReal ≤ exp (-t_opt * u + ProbabilityTheory.cgf X μ t_opt) :=
    chernoff_bound_cgf ht_nonneg (h_int t_opt)
  have h2 : ProbabilityTheory.cgf X μ t_opt ≤ t_opt^2 * σ^2 / 2 := h_sgb t_opt
  have h3 : -t_opt * u + t_opt^2 * σ^2 / 2 = -u^2 / (2 * σ^2) := by
    rw [ht_def]
    field_simp
    ring
  calc (μ {ω | u ≤ X ω}).toReal
    _ ≤ exp (-t_opt * u + ProbabilityTheory.cgf X μ t_opt) := h1
    _ ≤ exp (-t_opt * u + t_opt^2 * σ^2 / 2) := exp_le_exp.mpr (by linarith)
    _ = exp (-u^2 / (2 * σ^2)) := congrArg exp h3
