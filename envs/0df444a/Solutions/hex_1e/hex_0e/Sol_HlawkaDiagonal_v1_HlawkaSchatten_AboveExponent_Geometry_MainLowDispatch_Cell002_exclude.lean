-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell002.exclude
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:44:49.591353+00:00
-- url     : https://prove2.me/submissions/8f2fb0dc-0d33-4ef3-9b6e-2388868f95cf

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_8d.hex_f7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowPayloads
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_6a.hex_66.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowActualDomain
import Definitions.hex_7e.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowActualTScore
import Definitions.hex_88.hex_58.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowBoxes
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
import Theorems.hex_92.hex_76.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowHulls_Cell002_hull
import Theorems.hex_34.hex_d7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_not_low_cell_payload
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell002
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.AboveExponent
open HlawkaSchatten.AboveExponent.Geometry HlawkaSchatten.AboveExponent.Checks.MainLow
/-- Complete actual-cell exclusion; finite checks, angular payment and vertex geometry are internal. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hdom : MainLowDomain (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))
      (Y.columnAbsRatio 2 2 2 ^ (p - 1)))
    (hbox : (mainLowBoxes (2 : Fin 21)).Contains
      (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0)) (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1)) (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2))
      (Y.columnAbsRatio 2 2 2 ^ (p - 1))) : False := by
  let n (j : Fin 3) : ℝ := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)
  let rho : ℝ := Y.columnAbsRatio 2 2 2 ^ (p - 1)
  change (⟨0, (16 / 25), (21 / 25), (19 / 50), (16 / 25), (0 / 1), (23 / 50)⟩ : MainLowBox).Contains (n 0) (n 1) (n 2) rho at hbox
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainLowBoxes, MainLowBox.Contains] at hbox
  rcases hbox with ⟨ha0, ha1, hb0, hb1, hm0, hm1, hr⟩
  have ho := hdom.ordered
  have hs := hdom.size
  have hp01 := hdom.short01
  have hp12 := hdom.short12
  have hd0 := hdom.drift 0
  have hd1 := hdom.drift 1
  have hd2 := hdom.drift 2
  change n 1 ≤ n 0 at ho
  change (1 : ℝ) ≤ ∑ j, n j at hs
  change (4 / 25 : ℝ) ≤ n 0 + n 1 at hp01
  change (4 / 25 : ℝ) ≤ n 1 + n 2 at hp12
  change (-19 / 50 : ℝ) ≤ n 0 - (19 / 50 : ℝ) * ((∑ j, n j) - n 0) at hd0
  change (-19 / 50 : ℝ) ≤ n 1 - (19 / 50 : ℝ) * ((∑ j, n j) - n 1) at hd1
  change (-19 / 50 : ℝ) ≤ n 2 - (19 / 50 : ℝ) * ((∑ j, n j) - n 2) at hd2
  simp only [Fin.sum_univ_three] at hs hd0 hd1 hd2
  have hh : ∃ w : Fin lowCellPayload002.vertexCount → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j : Fin 3, (∑ i, w i * ((lowCellPayload002.parameters i).point j : ℝ)) =
        (![n 0, n 1, n 2] : Fin 3 → ℝ) j := by
    apply Checks.MainLowHulls.Cell002.hull (n 0) (n 1) (n 2)
    all_goals linarith only [ha0, ha1, hb0, hb1, hm0, hm1, ho, hs, hp01, hp12, hd0, hd1, hd2]
  obtain ⟨w, hwn, hws, hn⟩ := hh
  have hn' (j : Fin 3) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j) =
      ∑ i, w i * ((lowCellPayload002.parameters i).point j : ℝ) := by
    have h := (hn j).symm
    fin_cases j <;> simpa [n] using h
  have htag (v : Fin lowCellPayload002.vertexCount) :
      (lowCellPayload002.parameters v).ProjectionContains rho := by
    rw [LowParameters.ProjectionContains, lowCellPayload002.sameKind v]
    change rho ≤ (1 / 9 : ℝ)
    exact hr.2
  exact Y.not_low_cell_payload hp hp3 hw hD0 hD1 hT hhead lowCellPayload002 w hwn hws hn' htag
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.MainLowDispatch.Cell002
