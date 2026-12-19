-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.all_d_columns_through_seventeen_fourths
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:44:54.120625+00:00
-- url     : https://prove2.me/submissions/bfdee894-3ad8-41bf-93e6-a0d2a8e765ce

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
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
import Theorems.hex_db.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_at_most_one_t_column
import Theorems.hex_6e.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_no_one_t_high
import Theorems.hex_ad.hex_88.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_no_one_t_low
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
/-- Both original low and high arguments exclude the same actual exceptional column. -/
private theorem SharpTriple.no_one_t_through_seventeen_fourths {p : ℝ}
    (hp : criticalExponent < p) (hp4 : p ≤ 17/4) (Y : SharpTriple p) (k : Fin 3)
    (hw : ∀ m,0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn k k) (hD : ∀ m,m≠k → Y.IsDColumn m m)
    (hhead : stationarityTotal Y.inputs k < Y.pairUnit k k) : False := by
  by_cases hp3 : p ≤ 3
  · exact Y.no_one_t_low hp hp3 k hw hT hD hhead
  · exact Y.no_one_t_high hp (le_of_not_ge hp3) hp4 k hw hT hD
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- All original actual signed column labels are negative once the exceptional case is excluded. -/
theorem _root_.solution {p : ℝ}
    (hp : criticalExponent < p) (hp4 : p ≤ 17/4) (Y : SharpTriple p)
    (hw : ∀ m,0 < stationarityTotal Y.inputs m)
    (hlabel : ∀ m,Y.HasColumnLabel m m)
    (hhead : ∀ m,Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m) :
    ∀ m,Y.IsDColumn m m := by
  have hu := Y.at_most_one_t_column hp hw hlabel
  intro m
  rcases hlabel m with hD | hT
  · exact hD
  · have hD (j : Fin 3) (hjm : j≠m) : Y.IsDColumn j j := by
      rcases hlabel j with hd | ht
      · exact hd
      · exact False.elim (hjm (hu j m ht hT))
    exact False.elim (Y.no_one_t_through_seventeen_fourths hp hp4 m hw hT hD (hhead m hT))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
