-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell003.hull
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:00:45.107003+00:00
-- url     : https://prove2.me/submissions/3e52e066-bffb-426f-83c3-1f728de3fa78

import Definitions.hex_1e.hex_4a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_PeaksCell3Final
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_d2.hex_bd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell003
import Definitions.hex_35.hex_f6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakPayloads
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
import Theorems.hex_cb.hex_51.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_PeaksCell3_coverage
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
private theorem point_identity (v : Fin 8) (j : Fin 3) :
    ((peakCellPayload003.parameters v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3.vertices v j := by
  change (((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7] : Fin 8 → PeakParameters) v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3.vertices,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params0,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params1,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params2,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params3,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6,HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
theorem _root_.solution (a b m : ℝ)
    (h0 : (7 / 10 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (19 / 50 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-7 / 10 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (3 / 5 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin peakCellPayload003.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*((peakCellPayload003.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by
  obtain ⟨w,hw,hs,ha,hb,hm⟩ := HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3.coverage a b m h0 h1 h2 h3 h4 h5 h6
  refine ⟨w,hw,hs,?_⟩
  change ∀ j : Fin 3,(∑ v : Fin 8,w v*(((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7] : Fin 8 → PeakParameters) v).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j
  have hp (v : Fin 8) (j : Fin 3) : (((![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7] : Fin 8 → PeakParameters) v).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3.vertices v j := point_identity v j
  intro j
  simp_rw [hp]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell003
