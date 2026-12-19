-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.main_t_omitted_row_budget
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:14:36.755402+00:00
-- url     : https://prove2.me/submissions/15481816-336b-4e26-98ec-89fd3b7f5c40

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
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
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_af.hex_9a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_input_row_at_heads
import Theorems.hex_9c.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_other_head_power
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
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
private theorem head_pos {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (m : Fin 3) : 0 < Y.pairUnit m m := by
  rcases hlabel m with hd | ht
  · exact (Y.d_column_dominance hp m m (hw m) hd).1
  · exact (hw m).trans (hhead m ht)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The original T input row pays its full capped budget after omitting its diagonal. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (hT : Y.IsTColumn 2 2) :
    1 ≤ min 1 (Y.columnAbsRatio 0 0 2 ^ p) + min 1 (Y.columnAbsRatio 1 1 2 ^ p) := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd := head_pos hp Y hw hlabel hhead
  let X := Y.columnAbsRatio 0 0 2 ^ p
  let Z := Y.columnAbsRatio 1 1 2 ^ p
  let d0 := Y.pairUnit 0 0 ^ p
  let d1 := Y.pairUnit 1 1 ^ p
  let h := |Y.inputUnit 2 2| ^ p
  let F := 1 - h
  have hX : 0 ≤ X := Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd 0).le) _
  have hZ : 0 ≤ Z := Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd 1).le) _
  have hd0 := Y.t_column_other_head_power hp 2 hT 0 (by decide) (hd 0)
  have hd1 := Y.t_column_other_head_power hp 2 hT 1 (by decide) (hd 1)
  have hF : 0 < F := (Real.rpow_pos_of_pos (hd 0) p).trans_le hd0
  have hrow := Y.input_row_at_heads hp0 hd 2
  simp only [Fin.sum_univ_three] at hrow
  have he : Y.columnAbsRatio 2 2 2 ^ p * Y.pairUnit 2 2 ^ p = h := by
    dsimp only [SharpTriple.columnAbsRatio, h]
    rw [Real.div_rpow (abs_nonneg _) (hd 2).le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hd 2) p).ne']
  rw [he] at hrow
  have hfirst := mul_le_mul_of_nonneg_left hd0 hX
  have hsecond := mul_le_mul_of_nonneg_left hd1 hZ
  have hsum : 1 ≤ X + Z := by
    apply (mul_le_mul_iff_left₀ hF).mp
    dsimp only [F, h, X, Z] at *
    nlinarith only [hrow, hfirst, hsecond]
  change 1 ≤ min 1 X + min 1 Z
  by_cases hx : 1 ≤ X
  · rw [min_eq_left hx]
    have hz : 0 ≤ min 1 Z := le_min zero_le_one hZ
    linarith only [hz]
  · rw [min_eq_right (le_of_not_ge hx)]
    by_cases hz : 1 ≤ Z
    · rw [min_eq_left hz]
      linarith only [hX]
    · rw [min_eq_right (le_of_not_ge hz)]
      exact hsum
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
