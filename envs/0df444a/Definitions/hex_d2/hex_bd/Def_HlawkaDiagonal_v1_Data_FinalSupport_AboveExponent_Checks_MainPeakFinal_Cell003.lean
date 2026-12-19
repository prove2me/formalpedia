-- Prove2me | Definitions.hex_d2.hex_bd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell003
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell003
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T04:50:27.292683+00:00
-- url     : https://prove2.me/theorems/d2bd7d4e-db0a-52a2-8d42-747bca6ed2cf
-- title:
--   Final local support: Cell003
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainPeakFinal/Cell003.lean; Git blob 9414f70793ce34e3704c9ee360bc9c745df37f7c; source SHA-256 fe82c989e4a24a483c96950d7cc2c3e334ce5e6393ae906efc66c4995cb70edd; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def xyz : Fin 3 → ℚ := ![(446723 / 1000000), (497537 / 1000000), (467011 / 1000000)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params0 : PeakParameters :=
  ⟨3,0,![(7 / 10), (19 / 50), (3 / 5)],xyz,![(297967 / 500000), (27677 / 50000), (472767 / 1000000)],![(6013 / 500000), (141643 / 1000000), (11861 / 50000), (169191 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params1 : PeakParameters :=
  ⟨3,1,![(7 / 10), (19 / 50), (1 / 1)],xyz,![(5813 / 12500), (213683 / 500000), (38551 / 100000)],![(0 / 1), (9711 / 125000), (59 / 320), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params2 : PeakParameters :=
  ⟨3,2,![(7 / 10), (7 / 10), (3 / 5)],xyz,![(83893 / 125000), (658571 / 1000000), (287549 / 500000)],![(1713 / 50000), (4623 / 25000), (43957 / 250000), (207119 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params3 : PeakParameters :=
  ⟨3,3,![(7 / 10), (7 / 10), (1 / 1)],xyz,![(490601 / 1000000), (12047 / 25000), (463441 / 1000000)],![(0 / 1), (11481 / 100000), (105933 / 1000000), (103 / 100000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params4 : PeakParameters :=
  ⟨3,4,![(1 / 1), (19 / 50), (3 / 5)],xyz,![(491829 / 1000000), (43119 / 100000), (392599 / 1000000)],![(0 / 1), (0 / 1), (199911 / 1000000), (57667 / 500000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params5 : PeakParameters :=
  ⟨3,5,![(1 / 1), (19 / 50), (1 / 1)],xyz,![(591667 / 1000000), (70043 / 125000), (242081 / 500000)],![(4827 / 100000), (43589 / 1000000), (125857 / 500000), (18237 / 500000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params6 : PeakParameters :=
  ⟨3,6,![(1 / 1), (7 / 10), (3 / 5)],xyz,![(547263 / 1000000), (260357 / 500000), (124017 / 250000)],![(4607 / 1000000), (21171 / 500000), (8109 / 62500), (30723 / 200000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params7 : PeakParameters :=
  ⟨3,7,![(1 / 1), (7 / 10), (1 / 1)],xyz,![(7839 / 15625), (475123 / 1000000), (235551 / 500000)],![(3 / 500), (9117 / 1000000), (108451 / 1000000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003


