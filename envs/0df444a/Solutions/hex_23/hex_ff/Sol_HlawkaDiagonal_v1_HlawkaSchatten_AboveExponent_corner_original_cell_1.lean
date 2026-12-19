-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_original_cell_1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:20:35.78099+00:00
-- url     : https://prove2.me/submissions/0b6bd3bb-6869-4dd3-8dbd-918b0cc3f643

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
import Theorems.hex_e6.hex_1b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_le_natRat_rpow_iff
import Theorems.hex_3b.hex_5b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_natRat_rpow_le_iff
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Checks.RationalPower
/-- Original fixed scalar corner cell1, including both closed exponent endpoints. -/
theorem _root_.solution :
    (2 : ℝ) ^ (1 - 1 / (87 / 50 : ℝ)) ≤ (13429 / 10000 : ℝ) ∧
      ((87 / 50 : ℝ) * (13429 / 10000 : ℝ) * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^
        (((87 / 50 : ℝ) + 1) / ((87 / 50 : ℝ) - 1)) ≤ (357 / 10000 : ℝ) ∧
      (123 / 5000 : ℝ) ≤ 2 * (2 / 25 : ℝ) ^ (87 / 50 : ℝ) ∧
      (357 / 10000 : ℝ) / (1 - 2 * (357 / 10000 : ℝ)) < (1 + 1 / (87 / 50 : ℝ)) * (2 * (57 / 20000 : ℝ) + (123 / 5000 : ℝ)) := by
  have hC : (2 : ℝ) ^ (37 / 87 : ℝ) ≤ (13429 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 2) (b := 1) (c := 13429) (d := 10000) (m := 37) (n := 87) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hZ : (1168323 / 2875000 : ℝ) ^ (137 / 37 : ℝ) ≤ (357 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 1168323) (b := 2875000) (c := 357) (d := 10000) (m := 137) (n := 37) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hR : (123 / 10000 : ℝ) ≤ (2 / 25 : ℝ) ^ (87 / 50 : ℝ) :=
    by
    convert! (le_natRat_rpow_iff (a := 2) (b := 25) (c := 123) (d := 10000) (m := 87) (n := 50) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hC using 1 <;> norm_num
  · convert! hZ using 1 <;> norm_num
  · nlinarith only [hR]
  · norm_num
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
