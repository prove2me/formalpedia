-- Prove2me | solution 1 for largeCoords_card_mul_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:54.117151+00:00
-- url     : https://prove2.me/submissions/edb9baa6-535e-4119-af5e-fef5f1cec77a

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (R : ℝ)
    (hτ : 0 < τ) (hθ : l1norm θ ≤ 2 * R) :
    (largeCoords θ τ).card * τ < 2 * R + τ := by
  have hsum_large : ∑ j ∈ largeCoords θ τ, τ ≤ ∑ j ∈ largeCoords θ τ, ‖θ j‖ := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [largeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact le_of_lt hj
  have hsum_large' : ∑ j ∈ largeCoords θ τ, ‖θ j‖ ≤ l1norm θ := by
    unfold l1norm
    apply Finset.sum_le_univ_sum_of_nonneg
    intro x
    exact norm_nonneg _
  have hcard_τ : (largeCoords θ τ).card * τ = ∑ j ∈ largeCoords θ τ, τ := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard_τ]
  calc ∑ j ∈ largeCoords θ τ, τ
      ≤ ∑ j ∈ largeCoords θ τ, ‖θ j‖ := hsum_large
    _ ≤ l1norm θ := hsum_large'
    _ ≤ 2 * R := hθ
    _ < 2 * R + τ := by linarith
