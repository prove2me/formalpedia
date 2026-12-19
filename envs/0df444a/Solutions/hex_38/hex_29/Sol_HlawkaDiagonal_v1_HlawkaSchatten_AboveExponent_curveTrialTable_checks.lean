-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.curveTrialTable_checks
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:33:40.926899+00:00
-- url     : https://prove2.me/submissions/fa058fc3-59f3-43f8-9652-44c355b062b3

import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_e1.hex_83.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveData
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
import Theorems.hex_82.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow00_certificate_batch_001
import Theorems.hex_75.hex_ea.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow01_certificate_batch_001
import Theorems.hex_9d.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow02_certificate_batch_001
import Theorems.hex_a9.hex_ca.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow03_certificate_batch_001
import Theorems.hex_a1.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow10_certificate_batch_001
import Theorems.hex_9e.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow11_certificate_batch_001
import Theorems.hex_79.hex_35.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow12_certificate_batch_001
import Theorems.hex_6a.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow13_certificate_batch_001
import Theorems.hex_02.hex_a0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow20_certificate_batch_001
import Theorems.hex_48.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow21_certificate_batch_001
import Theorems.hex_e7.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow22_certificate_batch_001
import Theorems.hex_92.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow23_certificate_batch_001
import Theorems.hex_55.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow30_certificate_batch_001
import Theorems.hex_8a.hex_6e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow31_certificate_batch_001
import Theorems.hex_73.hex_6c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow32_certificate_batch_001
import Theorems.hex_e5.hex_57.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow33_certificate_batch_001
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row00 :
    curveRowCheck 0 0 (curveTrialTable 0 0) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow00.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row01 :
    curveRowCheck 0 1 (curveTrialTable 0 1) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow01.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row02 :
    curveRowCheck 0 2 (curveTrialTable 0 2) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow02.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row03 :
    curveRowCheck 0 3 (curveTrialTable 0 3) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow03.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row10 :
    curveRowCheck 1 0 (curveTrialTable 1 0) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow10.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row11 :
    curveRowCheck 1 1 (curveTrialTable 1 1) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow11.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row12 :
    curveRowCheck 1 2 (curveTrialTable 1 2) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow12.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row13 :
    curveRowCheck 1 3 (curveTrialTable 1 3) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow13.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row20 :
    curveRowCheck 2 0 (curveTrialTable 2 0) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow20.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row21 :
    curveRowCheck 2 1 (curveTrialTable 2 1) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow21.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row22 :
    curveRowCheck 2 2 (curveTrialTable 2 2) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow22.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row23 :
    curveRowCheck 2 3 (curveTrialTable 2 3) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow23.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row30 :
    curveRowCheck 3 0 (curveTrialTable 3 0) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow30.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row31 :
    curveRowCheck 3 1 (curveTrialTable 3 1) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow31.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row32 :
    curveRowCheck 3 2 (curveTrialTable 3 2) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow32.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
private theorem curveTrialTable_row33 :
    curveRowCheck 3 3 (curveTrialTable 3 3) = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.TrialCurveRow33.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every typed original row is checked, with no finite premise or omitted index. -/
theorem _root_.solution : ∀ j r, curveRowCheck j r (curveTrialTable j r) = true := by
  intro j r
  fin_cases j <;> fin_cases r
  · exact curveTrialTable_row00
  · exact curveTrialTable_row01
  · exact curveTrialTable_row02
  · exact curveTrialTable_row03
  · exact curveTrialTable_row10
  · exact curveTrialTable_row11
  · exact curveTrialTable_row12
  · exact curveTrialTable_row13
  · exact curveTrialTable_row20
  · exact curveTrialTable_row21
  · exact curveTrialTable_row22
  · exact curveTrialTable_row23
  · exact curveTrialTable_row30
  · exact curveTrialTable_row31
  · exact curveTrialTable_row32
  · exact curveTrialTable_row33
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
