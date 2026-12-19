-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.main_t_extra_linear_budget
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:29:09.124582+00:00
-- url     : https://prove2.me/submissions/0a04d6da-ada3-43a2-8452-60a0a9b39131

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_fa.hex_67.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_lengths
import Theorems.hex_af.hex_be.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_input_ratio_domains
import Theorems.hex_4b.hex_5c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_ratio_domains
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_vectors {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  fin_cases i <;> simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The original extra T-row linear budget is strict on the actual one-T sharp triple. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2) :
    1 < Y.columnAbsRatio 0 0 2 + Y.columnAbsRatio 1 1 2 - Y.columnAbsRatio 2 2 2 := by
  let a := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0)
  let b := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1)
  let m := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2)
  let X := Y.columnAbsRatio 0 0 2
  let Z := Y.columnAbsRatio 1 1 2
  let h := Y.columnAbsRatio 2 2 2
  have hPsum : (∑ i : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i)) =
      pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
    simp [Fin.sum_univ_three, pair_vectors, projectionNext, projectionPrev, pairSizeSum,
      add_comm, add_left_comm, add_assoc]
  have hcost := Y.cost_eq
  rw [Y.total_one, mul_one] at hcost
  have hreserve := mul_pos (sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2)
    (sub_pos.mpr Y.input_sum_gt_one)
  have hglobal : 1 + (a + b + m) <
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 0) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) := by
    rw [← hPsum] at hcost
    simp only [Fin.sum_univ_three, inputSizeSum] at hcost hreserve
    change 0 < (1 - sharpReciprocal p) * (a + b + m - 1) at hreserve
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 0) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) +
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) = (2 - sharpReciprocal p) * (a + b + m) +
        sharpReciprocal p at hcost
    nlinarith only [hcost, hreserve]
  have hrow0 := Y.column_head_lengths hp 0 0 false (hw 0) hD0 (by simp)
  have hrow1 := Y.column_head_lengths hp 1 1 false (hw 1) hD1 (by simp)
  have hrow2 := Y.column_head_lengths hp 2 2 true (hw 2) hT (fun _ => hhead)
  have hcap0 := (Y.d_column_input_ratio_domains hp 0 0 (hw 0) hD0 1).2.le
  have hcap1 := (Y.d_column_input_ratio_domains hp 1 1 (hw 1) hD1 0).2.le
  have hv := (Y.t_column_ratio_domains hp 2 2 (hw 2) hT hhead).1.2.le
  have hP0 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 0) ≤ b + m * X := by
    have he := hrow0.2
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 0) = b * Y.columnAbsRatio 0 0 1 + m * X at he
    have hh := mul_le_mul_of_nonneg_left hcap0 (Y.input_pos 1).le
    change b * Y.columnAbsRatio 0 0 1 ≤ b * 1 at hh
    nlinarith only [he, hh]
  have hP1 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) ≤ a + m * Z := by
    have he := hrow1.2
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) = m * Z + a * Y.columnAbsRatio 1 1 0 at he
    have hh := mul_le_mul_of_nonneg_left hcap1 (Y.input_pos 0).le
    change a * Y.columnAbsRatio 1 1 0 ≤ a * 1 at hh
    nlinarith only [he, hh]
  have hP2 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) ≤ 1 - m * h := by
    have he := hrow2.1
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) = Y.columnTotalRatio 2 2 + (-1) * m * h at he
    change Y.columnTotalRatio 2 2 ≤ 1 at hv
    nlinarith only [he, hv]
  change 1 < X + Z - h
  apply (mul_lt_mul_iff_right₀ (Y.input_pos 2)).mp
  change m * 1 < m * (X + Z - h)
  nlinarith only [hglobal, hP0, hP1, hP2]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
