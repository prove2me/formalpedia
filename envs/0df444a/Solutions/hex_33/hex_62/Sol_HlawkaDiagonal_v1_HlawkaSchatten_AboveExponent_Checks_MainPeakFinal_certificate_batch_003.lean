-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.certificate_batch_003
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:52:12.408661+00:00
-- url     : https://prove2.me/submissions/45d5e39a-c875-4973-bdf4-794230b09ac6

import Definitions.hex_f2.hex_17.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch015
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_46.hex_0b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell001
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked716 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow716.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked717 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow717.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked718 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow718.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked719 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow719.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked720 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow720.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked721 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow721.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked722 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow722.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked723 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow723.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked724 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow724.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked725 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow725.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked726 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow726.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked727 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow727.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked728 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow728.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked729 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow729.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked730 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow730.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked731 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow731.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked732 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow732.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked733 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow733.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked734 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow734.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked735 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow735.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001

theorem solution :
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params2.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow716.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params2.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow717.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params2.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow718.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params2.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow719.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params2.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow720.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params3.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow721.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params3.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow722.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params3.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow723.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params3.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow724.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params3.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow725.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params4.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow726.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params4.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow727.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params4.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow728.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params4.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow729.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params4.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow730.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params5.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow731.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params5.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow732.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params5.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow733.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params5.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow734.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params5.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow735.row = true) := by
  exact ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked716, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked717, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked718, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked719, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked720, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked721, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked722, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked723, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked724, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked725, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked726, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked727, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked728, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked729, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked730, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked731, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked732, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked733, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked734, HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked735⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
