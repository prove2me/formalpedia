-- Prove2me | Definitions.hex_05.hex_68.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell002
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell002
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T22:34:53.853599+00:00
-- url     : https://prove2.me/theorems/0568ac1e-975a-5cb9-bdf6-94387959f0ff
-- title:
--   Final local support: Cell002
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowFinal/Cell002.lean; Git blob 4771821ae1de12033d8ec49426365270a2aaafad; source SHA-256 79846f3157a71bff4ff17571df71d4f417402ad82836dfa08c3b81550546b82a; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(22679 / 100000), (348373 / 1000000), (471789 / 1000000)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params0 : LowParameters :=
  ⟨2, 0, .low, ![(16 / 25), (19 / 50), (19 / 2500)], theta, ![(412543 / 1000000), (42933 / 100000), (5683 / 15625), (89169 / 250000), (0 / 1), (0 / 1), (3551 / 100000), (16571 / 100000), (29707 / 500000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params1 : LowParameters :=
  ⟨2, 1, .low, ![(16 / 25), (19 / 50), (23 / 50)], theta, ![(90651 / 250000), (433113 / 1000000), (116763 / 500000), (123631 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params2 : LowParameters :=
  ⟨2, 2, .low, ![(16 / 25), (16 / 25), (133 / 1250)], theta, ![(9029 / 20000), (11377 / 25000), (22041 / 50000), (428539 / 1000000), (0 / 1), (0 / 1), (0 / 1), (80329 / 500000), (27779 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params3 : LowParameters :=
  ⟨2, 3, .low, ![(16 / 25), (16 / 25), (23 / 50)], theta, ![(9249 / 20000), (447879 / 1000000), (361737 / 1000000), (291487 / 1000000), (0 / 1), (0 / 1), (0 / 1), (4843 / 200000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params4 : LowParameters :=
  ⟨2, 4, .low, ![(21 / 25), (19 / 50), (209 / 2500)], theta, ![(448929 / 1000000), (455663 / 1000000), (93011 / 200000), (14351 / 31250), (0 / 1), (0 / 1), (58191 / 1000000), (29821 / 200000), (11853 / 200000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params5 : LowParameters :=
  ⟨2, 5, .low, ![(21 / 25), (19 / 50), (23 / 50)], theta, ![(5642 / 15625), (435543 / 1000000), (14189 / 31250), (227113 / 1000000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params6 : LowParameters :=
  ⟨2, 6, .low, ![(21 / 25), (16 / 25), (114 / 625)], theta, ![(97747 / 200000), (458547 / 1000000), (477001 / 1000000), (491057 / 1000000), (0 / 1), (0 / 1), (0 / 1), (137271 / 1000000), (2717 / 100000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params7 : LowParameters :=
  ⟨2, 7, .low, ![(21 / 25), (16 / 25), (23 / 50)], theta, ![(31431 / 62500), (25007 / 50000), (500001 / 1000000), (5907 / 15625), (0 / 1), (0 / 1), (0 / 1), (4851 / 100000), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002


