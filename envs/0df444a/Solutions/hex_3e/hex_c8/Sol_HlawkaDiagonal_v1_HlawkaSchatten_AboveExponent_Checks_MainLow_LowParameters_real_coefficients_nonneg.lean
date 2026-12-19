-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.real_coefficients_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:41:58.590103+00:00
-- url     : https://prove2.me/submissions/70a1eb00-2c5f-494a-ad28-4f461716c123

import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- All original supported coefficients are nonnegative, including the extra T input weight. -/
private theorem LowParameters.coefficients_nonneg (P : LowParameters) (hP : P.Admissible)
    (j : Fin 4) (i : Fin 3) : 0 ≤ P.C j i := by
  have ht := hP.1 i
  have hp (k : Fin 3) : 0 ≤ P.point k := (hP.2.2.2.2.1 k).1
  have hw : 0 ≤ P.u := hP.2.1 8
  have hm (k : Fin 3) : 0 ≤ if i = k then P.theta i else 1 - P.theta i := by
    split_ifs
    · exact ht.1
    · exact sub_nonneg.mpr ht.2
  fin_cases j
  · change 0 ≤ P.theta i
    exact ht.1
  · change 0 ≤ P.point 0 * (if i = 0 then P.theta i else 1 - P.theta i)
    exact mul_nonneg (hp 0) (hm 0)
  · change 0 ≤ P.point 1 * (if i = 1 then P.theta i else 1 - P.theta i)
    exact mul_nonneg (hp 1) (hm 1)
  · change 0 ≤ P.point 2 * (if i = 2 then P.theta i else 1 - P.theta i) + P.u
    exact add_nonneg (mul_nonneg (hp 2) (hm 2)) hw
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Every coefficient has exactly its required real nonnegative sign in the endpoint consumer. -/
theorem _root_.solution (P : LowParameters) (hP : P.Admissible)
    (j : Fin 4) (i : Fin 3) : (0 : ℝ) ≤ (P.C j i : ℝ) := by
  exact_mod_cast P.coefficients_nonneg hP j i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
