-- Prove2me | solution 1 for ProbabilityTheory.covarianceBilin_apply_prod
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:43:08.184891+00:00
-- url     : https://prove2.me/submissions/2c14452c-50fa-4a40-a9e9-69788c2914f8

import Theorems.hex_29.hex_87.Thm_ProbabilityTheory_IsGaussian_covarianceBilin_apply
import Theorems.hex_95.hex_bc.Thm_ProbabilityTheory_covariance_fun_add_left
import Theorems.hex_13.hex_11.Thm_ProbabilityTheory_covariance_fun_add_right
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Topology.MetricSpace.MetricSeparated

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covariance matrix

-/


open MeasureTheory InnerProductSpace NormedSpace WithLp
open scoped ENNReal NNReal Matrix

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (x y : WithLp 2 (ℝ × ℝ)) :
    covarianceBilin (μ.map (fun ω ↦ toLp 2 (X ω, Y ω))) x y =
      x.fst * y.fst * Var[X; μ] + (x.fst * y.snd + x.snd * y.fst) * cov[X, Y; μ] +
      x.snd * y.snd * Var[Y; μ] := by
  have := hX.aemeasurable
  have := hY.aemeasurable
  nth_rw 1 [covarianceBilin_apply_eq_cov, covariance_map_fun]
  · simp only [prod_inner_apply, ofLp_fst, RCLike.inner_apply', conj_trivial, ofLp_snd]
    rw [covariance_fun_add_left, covariance_fun_add_right, covariance_fun_add_right]
    · simp_rw [covariance_const_mul_left, covariance_const_mul_right]
      rw [covariance_comm X Y, covariance_self, covariance_self]
      · ring
      · exact hY.aemeasurable
      · exact hX.aemeasurable
    any_goals exact MemLp.const_mul (by assumption) _
    exact hX.const_mul _ |>.add <| hY.const_mul _
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
      (MemLp.of_fst_of_snd_prodLp ⟨hX, hY⟩)
