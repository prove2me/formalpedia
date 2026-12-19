-- Prove2me | Definitions.hex_79.hex_79.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell006
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell006
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T22:34:54.240128+00:00
-- url     : https://prove2.me/theorems/79793bfe-87d9-50f1-99e3-b2a4bbdfdc2e
-- title:
--   Final local support: Cell006
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowFinal/Cell006.lean; Git blob 306ebcb43a7c46430923983e58b6184de6684687; source SHA-256 11272cee3b7df30cc382da66d1b3435c3223f32f7754208fc3f9e0d73f679397; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(28821 / 125000), (74739 / 200000), (119267 / 200000)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params0 : LowParameters :=
  ⟨6, 0, .low, ![(21 / 25), (12 / 25), (76 / 625)], theta, ![(472207 / 1000000), (232069 / 500000), (383143 / 1000000), (184931 / 500000), (0 / 1), (0 / 1), (36649 / 1000000), (43053 / 250000), (17927 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params1 : LowParameters :=
  ⟨6, 1, .low, ![(21 / 25), (12 / 25), (23 / 50)], theta, ![(189911 / 500000), (436599 / 1000000), (17049 / 50000), (80863 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params2 : LowParameters :=
  ⟨6, 2, .low, ![(21 / 25), (18 / 25), (133 / 625)], theta, ![(20969 / 40000), (473323 / 1000000), (40893 / 100000), (179697 / 500000), (0 / 1), (0 / 1), (0 / 1), (77043 / 500000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params3 : LowParameters :=
  ⟨6, 3, .low, ![(21 / 25), (18 / 25), (23 / 50)], theta, ![(548113 / 1000000), (33183 / 62500), (439573 / 1000000), (262117 / 1000000), (0 / 1), (0 / 1), (0 / 1), (18191 / 250000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params4 : LowParameters :=
  ⟨6, 4, .low, ![(1 / 1), (12 / 25), (114 / 625)], theta, ![(440041 / 1000000), (408883 / 1000000), (85263 / 200000), (384303 / 1000000), (0 / 1), (0 / 1), (20521 / 1000000), (131267 / 1000000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params5 : LowParameters :=
  ⟨6, 5, .low, ![(1 / 1), (12 / 25), (23 / 50)], theta, ![(230251 / 500000), (444589 / 1000000), (105243 / 250000), (201813 / 1000000), (0 / 1), (0 / 1), (14143 / 1000000), (14553 / 500000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params6 : LowParameters :=
  ⟨6, 6, .low, ![(1 / 1), (18 / 25), (171 / 625)], theta, ![(514399 / 1000000), (461567 / 1000000), (461097 / 1000000), (180249 / 500000), (0 / 1), (0 / 1), (0 / 1), (15191 / 125000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params7 : LowParameters :=
  ⟨6, 7, .low, ![(1 / 1), (18 / 25), (23 / 50)], theta, ![(562893 / 1000000), (270617 / 500000), (56643 / 125000), (71971 / 250000), (0 / 1), (0 / 1), (0 / 1), (35793 / 500000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006


