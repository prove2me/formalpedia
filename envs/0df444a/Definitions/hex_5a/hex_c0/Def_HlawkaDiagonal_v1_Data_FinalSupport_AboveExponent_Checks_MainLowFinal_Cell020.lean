-- Prove2me | Definitions.hex_5a.hex_c0.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell020
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell020
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T22:35:50.262861+00:00
-- url     : https://prove2.me/theorems/5ac0f8f9-d945-5d3d-a922-42d418eb8772
-- title:
--   Final local support: Cell020
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowFinal/Cell020.lean; Git blob 55f148544d2e0c9ad385d4a87ee4e6649f930d59; source SHA-256 f7d0c6ebc5334b8ded97b47607a7820eb5d48abf8fcdb30dfcc2ec8b03abe58f; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(180411 / 500000), (197537 / 500000), (273291 / 500000)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params0 : LowParameters :=
  ⟨20, 0, .whole, ![(13 / 20), (13 / 25), (23 / 50)], theta, ![(614991 / 1000000), (68289 / 125000), (479777 / 1000000), (0 / 1), (0 / 1), (10659 / 500000), (25259 / 250000), (4269 / 40000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params1 : LowParameters :=
  ⟨20, 1, .whole, ![(13 / 20), (13 / 25), (1 / 1)], theta, ![(645431 / 1000000), (620737 / 1000000), (134631 / 250000), (0 / 1), (0 / 1), (85671 / 1000000), (31133 / 250000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params2 : LowParameters :=
  ⟨20, 2, .whole, ![(13 / 20), (13 / 20), (23 / 50)], theta, ![(109287 / 200000), (10657 / 20000), (183841 / 500000), (0 / 1), (0 / 1), (22951 / 1000000), (18417 / 1000000), (70399 / 1000000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params3 : LowParameters :=
  ⟨20, 3, .whole, ![(13 / 20), (13 / 20), (1 / 1)], theta, ![(75779 / 125000), (593231 / 1000000), (239087 / 500000), (0 / 1), (0 / 1), (11553 / 200000), (8957 / 250000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params4 : LowParameters :=
  ⟨20, 4, .whole, ![(1 / 1), (13 / 25), (23 / 50)], theta, ![(114607 / 200000), (69943 / 125000), (427729 / 1000000), (0 / 1), (0 / 1), (0 / 1), (28539 / 500000), (21393 / 200000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params5 : LowParameters :=
  ⟨20, 5, .whole, ![(1 / 1), (13 / 25), (1 / 1)], theta, ![(588773 / 1000000), (307847 / 500000), (120071 / 250000), (0 / 1), (0 / 1), (0 / 1), (46097 / 500000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params6 : LowParameters :=
  ⟨20, 6, .whole, ![(1 / 1), (1 / 1), (23 / 50)], theta, ![(661401 / 1000000), (320449 / 500000), (597921 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (105963 / 1000000), (45949 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params7 : LowParameters :=
  ⟨20, 7, .whole, ![(1 / 1), (1 / 1), (1 / 1)], theta, ![(42419 / 62500), (605249 / 1000000), (503157 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020


