-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_side_rational_weight_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:19:09.232436+00:00
-- url     : https://prove2.me/submissions/d406b37d-bfde-42b1-aa78-fc445a719ad6

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original rational side weight dominates the clipped affine lower bound. -/
theorem _root_.solution {v N d : ℝ} (hN : 0 ≤ N)
    (hvN : v ≤ 4 * N / 5) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    min (v / 2) (3 * N / 10 + 2 * N * d / 5) ≤
      min (v / 2) ((3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2)) := by
  have hden : 0 < 5 + 2 * d + 5 * d ^ 2 := by nlinarith only [hd.1, sq_nonneg d]
  apply le_min (min_le_left _ _) _
  by_cases hquarter : d ≤ 1 / 4
  · have hp := mul_nonneg hd.1 (sub_nonneg.mpr hquarter)
    have hbound : 5 + 2 * d + 5 * d ^ 2 ≤ 6 := by nlinarith only [hp, hquarter]
    have hminor : 3 * N / 10 + 2 * N * d / 5 ≤
        (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) := by
      apply (le_div_iff₀ hden).mpr
      have hh := mul_nonneg (mul_nonneg hN hd.1)
        (by linarith only [hbound] : 0 ≤ 12 - 2 * (5 + 2 * d + 5 * d ^ 2))
      nlinarith only [hh]
    exact (min_le_right _ _).trans hminor
  · have hpoly : 0 ≤ -5 + 22 * d - 5 * d ^ 2 := by
      have hh := mul_nonneg (by linarith only [hquarter] : 0 ≤ d - 1 / 4)
        (by linarith only [hd.2] : 0 ≤ 83 / 4 - 5 * d)
      nlinarith only [hh]
    have hmajor : 2 * N / 5 ≤ (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) := by
      apply (le_div_iff₀ hden).mpr
      have hh := mul_nonneg hN hpoly
      nlinarith only [hh]
    exact (min_le_left _ _).trans ((by linarith only [hvN] : v / 2 ≤ 2 * N / 5).trans hmajor)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
