-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.one_ninth_affine_diagonal_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:21:36.834794+00:00
-- url     : https://prove2.me/submissions/854fa8b9-e455-48bd-8b38-0bb1ec8e8b9e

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

/-- The original affine lower bound at the sole interior T endpoint. -/
theorem _root_.solution {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) :
    (1 - (11 / 5 : ℝ) * (t - 1 / 2)) / 3 ≤ (1 / 9 : ℝ) ^ t := by
  have hb : (0 : ℝ) < 1 / 9 := by norm_num
  have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog : -(11 / 5 : ℝ) ≤ Real.log (1 / 9 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, hlog9]
    linarith only [Real.log_three_lt_d9]
  have hhalf : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
    have hn := Real.rpow_nonneg hb.le (1 / 2 : ℝ)
    have hsq : ((1 / 9 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 1 / 9 := by
      rw [pow_two, ← Real.rpow_add hb]
      norm_num
    nlinarith only [hsq, hn]
  have hsplit : (1 / 9 : ℝ) ^ t = (1 / 3 : ℝ) * (1 / 9 : ℝ) ^ (t - 1 / 2) := by
    rw [← hhalf, ← Real.rpow_add hb]
    congr 1
    ring
  have hexp := Real.add_one_le_exp (Real.log (1 / 9 : ℝ) * (t - 1 / 2))
  rw [← Real.rpow_def_of_pos hb (t - 1 / 2)] at hexp
  have hprod := mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr ht)
  rw [hsplit]
  nlinarith only [hexp, hprod]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
