-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.low_d_functional_actual_identity
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:37:58.4887+00:00
-- url     : https://prove2.me/submissions/d721ba6d-f2e4-4352-9891-6bc5d1d8e568

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_64.hex_6f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LowActualExponent
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_62.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowDIdentity
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_02.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowScalarFunctional
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_74.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_LowAngularParameterPayment
import Definitions.hex_83.hex_1d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualArguments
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
import Theorems.hex_b5.hex_5c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_scalar_actual_value
import Theorems.hex_df.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_domains
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- The original D functional is its full primal contribution minus exactly its primed budget excess. -/
private theorem Checks.MainLow.LowParameters.dFunctional_actual_identity (P : LowParameters)
    {s : ℝ} (hs : 0 < s) (i : Fin 3) (d : ℝ) (x : Fin 4 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    P.dFunctional (1 / s) i d (fourNatArguments (fun j => x j ^ s)) =
      mainDPrimal P (s + 1) i x - (d / s) *
        (lowTrialLine (1 / s) * x 0 ^ s + (2 - lowTrialLine (1 / s)) *
          (x 1 ^ s + x 2 ^ s + x 3 ^ s) - 2) := by
  have hfin10 : (1 : Fin 4) ≠ 0 := by decide
  have hfin20 : (2 : Fin 4) ≠ 0 := by decide
  have hfin30 : (3 : Fin 4) ≠ 0 := by decide
  have harg (j : Fin 4) : fourNatArguments (fun k => x k ^ s) j.val = x j ^ s := by
    fin_cases j <;> rfl
  have h0 := P.scalar_actual_value hs (hx 0) i d 0
  have h1 := P.scalar_actual_value hs (hx 1) i d 1
  have h2 := P.scalar_actual_value hs (hx 2) i d 2
  have h3 := P.scalar_actual_value hs (hx 3) i d 3
  simp only [LowParameters.dFunctional, mainDPrimal, harg, Fin.sum_univ_four]
  rw [h0, h1, h2, h3]
  norm_num [hfin10, hfin20, hfin30]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- All four original actual D ratios have nonnegative signs, including any vanishing coordinate. -/
private theorem SharpTriple.main_d_primal_nonneg {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) (hw : 0 < stationarityTotal Y.inputs i)
    (hD : Y.IsDColumn i i) :
    ∀ j, 0 ≤ (![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0,
      Y.columnAbsRatio i i 1, Y.columnAbsRatio i i 2] : Fin 4 → ℝ) j := by
  have hd := Y.column_head_domains hp i i false hw hD (by simp)
  intro j
  fin_cases j
  · exact hd.2.1
  · exact (hd.2.2.1 0).1
  · exact (hd.2.2.1 1).1
  · exact (hd.2.2.1 2).1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- The SAME actual D score subtracts the original explicitly named primed excess. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (P : LowParameters) (i : Fin 3) (d : ℝ)
    (hw : 0 < stationarityTotal Y.inputs i) (hD : Y.IsDColumn i i) :
    P.dFunctional (1 / (p - 1)) i d (fourNatArguments (Y.mainDAngularArguments i)) =
      mainDPrimal P p i ![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0,
        Y.columnAbsRatio i i 1, Y.columnAbsRatio i i 2] -
      (d / (p - 1)) * Y.primedDExcess (lowTrialLine (1 / (p - 1))) i := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have h := P.dFunctional_actual_identity hs i d
    ![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0,
      Y.columnAbsRatio i i 1, Y.columnAbsRatio i i 2] (Y.main_d_primal_nonneg hp i hw hD)
  have he : (fun j : Fin 4 =>
      (![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0,
        Y.columnAbsRatio i i 1, Y.columnAbsRatio i i 2] : Fin 4 → ℝ) j ^ (p - 1)) =
      Y.mainDAngularArguments i := by
    funext j
    fin_cases j <;> rfl
  rw [he] at h
  simpa [SharpTriple.primedDExcess, Fin.sum_univ_three] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
