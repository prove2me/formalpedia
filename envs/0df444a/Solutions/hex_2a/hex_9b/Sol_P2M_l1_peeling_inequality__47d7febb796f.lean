-- Prove2me | solution 1 for P2M_l1_peeling_inequality__47d7febb796f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:03.143841+00:00
-- url     : https://prove2.me/submissions/81ba1ce4-efa9-417b-9266-3f7bca7e91ca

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
import Theorems.hex_c6.hex_2a.Thm_l1_peeling_inequality
import Theorems.hex_0e.hex_b0.Thm_sqrt_add_le_peeling

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) (τ R : ℝ)
    (hτ : 0 < τ) (hR : 0 ≤ R) (hθ : l1norm θ ≤ 2 * R) :
    l1norm θ ≤ Real.sqrt (2 * R) * τ ^ (-(1:ℝ)/2) * ‖θ‖ + ‖θ‖ + 2 * R := by
  have h := l1_peeling_inequality θ τ R hτ hθ
  -- We have √(2R/τ + 1) ≤ √(2R/τ) + 1 = √(2R) · τ^(-1/2) + 1
  have hsplit : Real.sqrt (2 * R / τ + 1) ≤ Real.sqrt (2 * R / τ) + 1 := by
    have h1 : 0 ≤ 2 * R / τ := by positivity
    have h2 : Real.sqrt (2 * R / τ + 1) ≤ Real.sqrt (2 * R / τ) + Real.sqrt 1 := by
      exact sqrt_add_le_peeling h1 (by norm_num : (0:ℝ) ≤ 1)
    simp at h2
    exact h2
  have hrewrite : Real.sqrt (2 * R / τ) = Real.sqrt (2 * R) * τ ^ (-(1:ℝ)/2) := by
    rw [Real.sqrt_div' (2 * R) (le_of_lt hτ)]
    rw [div_eq_mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_neg (le_of_lt hτ)]
    norm_num
  calc l1norm θ
      ≤ Real.sqrt (2 * R / τ + 1) * ‖θ‖ + 2 * R := h
    _ ≤ (Real.sqrt (2 * R / τ) + 1) * ‖θ‖ + 2 * R := by gcongr
    _ = Real.sqrt (2 * R / τ) * ‖θ‖ + ‖θ‖ + 2 * R := by ring
    _ = Real.sqrt (2 * R) * τ ^ (-(1:ℝ)/2) * ‖θ‖ + ‖θ‖ + 2 * R := by rw [hrewrite]
