-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpReciprocal_le_of_cyclicCost_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:33:42.488564+00:00
-- url     : https://prove2.me/submissions/ebe61a80-ea06-41ca-8fd7-4a4973d810d2

import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_36.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicCostPerInput_eq_gaps
import Theorems.hex_cb.hex_0b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_gapQuotient
import Theorems.hex_6a.hex_78.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_tripleGap
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- A nonpositive cyclic trial cost bounds the actual reciprocal infimum. -/
theorem _root_.solution {p ell t : ℝ} (hp : 2 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) (htrial : cyclicCostPerInput p ell t ≤ 0) :
    sharpReciprocal p ≤ ell := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hthree : (3 : ℝ) < (2 : ℝ) ^ p :=
    lt_trans (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℝ))
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp)
  have hroot : (3 : ℝ) ^ (1 / p) < 2 := by
    have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 3) hthree
      (one_div_pos.mpr hp0)
    simpa only [one_div, Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hp0.ne'] using h
  have hA : 1 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p t := by
    have hbase : (1 : ℝ) < t ^ p + 2 := by linarith [Real.rpow_nonneg ht0 p]
    simpa only [_root_.HlawkaSchatten.DiagonalConstruction.cyclicA, Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase (one_div_pos.mpr hp0)
  have hprod : (3 : ℝ) ^ (1 / p) * (2 - t) < 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 / p) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1])
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).le
      _ < 3 := by nlinarith only [hroot]
  have hD : 0 < _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) := by
    rw [cyclic_tripleGap hp0 ht0, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [hA, hprod]
  have hcost := htrial
  rw [cyclicCostPerInput_eq_gaps hp ell ht] at hcost
  have hquot : gapQuotient p (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) ≤ ell := by
    apply (div_le_iff₀ hD).mpr
    linarith only [hcost]
  exact (sharpReciprocal_le_gapQuotient hp1 _ _ _ hD).trans hquot
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
