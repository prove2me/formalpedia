-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.unit_row_discounted_power_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:55:51.975862+00:00
-- url     : https://prove2.me/submissions/a69ea7ee-5ee8-422c-8206-a6c61a8de30f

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
open scoped BigOperators
/-- The exact original two-capped/one-plain discounted row test is a unit-mass consequence. -/
theorem _root_.solution (z y : Fin 3 → ℝ) (q beta : ℝ)
    (hz0 : ∀ i,0 ≤ z i) (hz1 : ∀ i,z i ≤ 1) (hy : ∀ i,0 ≤ y i)
    (hmass : (∑ i,z i*y i^q)=1) (hbeta : z 2 ≤ beta) :
    1 ≤ min 1 (y 0^q)+min 1 (y 1^q)+beta*y 2^q := by
  have hterm (j : Fin 3) : z j*y j^q ≤ 1 := by
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => z i*y i^q)
      (fun i _ => mul_nonneg (hz0 i) (Real.rpow_nonneg (hy i) q)) (Finset.mem_univ j)
    simpa only [hmass] using h
  have h0 : z 0*y 0^q ≤ min 1 (y 0^q) := le_min (hterm 0)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz1 0) (Real.rpow_nonneg (hy 0) q))
  have h1 : z 1*y 1^q ≤ min 1 (y 1^q) := le_min (hterm 1)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz1 1) (Real.rpow_nonneg (hy 1) q))
  have h2 := mul_le_mul_of_nonneg_right hbeta (Real.rpow_nonneg (hy 2) q)
  rw [Fin.sum_univ_three] at hmass
  linarith only [hmass,h0,h1,h2]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
