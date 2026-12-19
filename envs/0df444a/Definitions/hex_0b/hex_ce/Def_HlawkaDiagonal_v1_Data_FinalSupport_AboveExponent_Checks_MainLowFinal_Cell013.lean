-- Prove2me | Definitions.hex_0b.hex_ce.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell013
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell013
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T22:35:09.253244+00:00
-- url     : https://prove2.me/theorems/0bce5abb-5f2f-57f1-b653-876a9983a2a9
-- title:
--   Final local support: Cell013
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowFinal/Cell013.lean; Git blob 89f8749bae1a20c4da10366abbb691ad60015bc7; source SHA-256 a4fdc0a1bdda25c6336aa99c11e7fcc3e95905f4ef9dff569d1ab28c68097e8a; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(153171 / 500000), (21493 / 62500), (228981 / 1000000)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params0 : LowParameters :=
  ⟨13, 0, .whole, ![(7 / 50), (7 / 50), (18 / 25)], theta, ![(292927 / 1000000), (273627 / 1000000), (138243 / 500000), (0 / 1), (0 / 1), (88641 / 1000000), (73547 / 1000000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params1 : LowParameters :=
  ⟨13, 1, .whole, ![(27 / 100), (27 / 100), (23 / 50)], theta, ![(13739 / 40000), (223059 / 1000000), (11749 / 40000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params2 : LowParameters :=
  ⟨13, 2, .whole, ![(7 / 25), (0 / 1), (18 / 25)], theta, ![(203743 / 500000), (24739 / 62500), (367557 / 1000000), (0 / 1), (0 / 1), (5829 / 125000), (54303 / 250000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params3 : LowParameters :=
  ⟨13, 3, .whole, ![(2 / 5), (0 / 1), (3 / 5)], theta, ![(105073 / 250000), (438063 / 1000000), (301049 / 1000000), (0 / 1), (0 / 1), (0 / 1), (152031 / 1000000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params4 : LowParameters :=
  ⟨13, 4, .whole, ![(2 / 5), (57 / 1250), (18 / 25)], theta, ![(372633 / 1000000), (201039 / 500000), (304601 / 1000000), (0 / 1), (0 / 1), (0 / 1), (81063 / 500000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params5 : LowParameters :=
  ⟨13, 5, .whole, ![(2 / 5), (7 / 50), (23 / 50)], theta, ![(174687 / 500000), (59791 / 200000), (117409 / 500000), (0 / 1), (0 / 1), (0 / 1), (22603 / 500000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params6 : LowParameters :=
  ⟨13, 6, .whole, ![(2 / 5), (2 / 5), (23 / 50)], theta, ![(182159 / 500000), (410793 / 1000000), (336571 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (32601 / 500000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params7 : LowParameters :=
  ⟨13, 7, .whole, ![(2 / 5), (2 / 5), (18 / 25)], theta, ![(404431 / 1000000), (213127 / 500000), (44551 / 125000), (0 / 1), (0 / 1), (7053 / 500000), (0 / 1), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013


