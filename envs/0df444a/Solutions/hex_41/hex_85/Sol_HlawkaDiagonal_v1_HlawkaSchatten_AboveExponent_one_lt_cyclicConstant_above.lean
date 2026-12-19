-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.one_lt_cyclicConstant_above
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:54:58.316116+00:00
-- url     : https://prove2.me/submissions/263918bd-32f0-440c-969a-c53b35341563

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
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
import Theorems.hex_a4.hex_49.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_rpow_three_lt_three_halves
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_61.hex_9d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclicRatio_le_constant
import Theorems.hex_da.hex_da.Thm_HlawkaSchatten_DiagonalConstruction_cyclic_denominator_pos
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The trial with parameter one has an explicit quotient. -/
private theorem cyclicRatio_one {p : ℝ} (hp : 1 < p) :
    _root_.HlawkaSchatten.DiagonalConstruction.cyclicRatio p 1 = (3 : ℝ) ^ (1 / p) / (3 * ((3 : ℝ) ^ (1 / p) - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA : _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p 1 = (3 : ℝ) ^ (1 / p) := by norm_num [_root_.HlawkaSchatten.DiagonalConstruction.cyclicA]
  have hB : _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p 1 = 2 := by
    simp only [_root_.HlawkaSchatten.DiagonalConstruction.cyclicB, sub_self, abs_zero, Real.zero_rpow hp0.ne', mul_zero, zero_add]
    simpa only [one_div] using Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hp0.ne'
  have hd := _root_.HlawkaSchatten.DiagonalConstruction.cyclic_denominator_pos hp (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hA, hB] at hd
  have hA1 : 0 < (3 : ℝ) ^ (1 / p) - 1 := by linarith
  rw [_root_.HlawkaSchatten.DiagonalConstruction.cyclicRatio, hA, hB]
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, abs_one, mul_one]
  have hd' : 0 < 6 * (3 : ℝ) ^ (1 / p) - 6 := by nlinarith [hd]
  apply (div_eq_div_iff hd'.ne'
    (show 3 * ((3 : ℝ) ^ (1 / p) - 1) ≠ 0 by positivity)).mpr
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The cyclic maximum is strictly greater than one above the threshold. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) :
    1 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hA1 : 1 < (3 : ℝ) ^ (1 / p) := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3) (one_div_pos.mpr hp0)
  have hA := rpow_three_lt_three_halves hp
  have ht : 1 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicRatio p 1 := by
    rw [cyclicRatio_one hp1]
    apply (lt_div_iff₀ (show 0 < 3 * ((3 : ℝ) ^ (1 / p) - 1) by positivity)).mpr
    nlinarith
  exact ht.trans_le (cyclicRatio_le_constant hp1 (by norm_num))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
