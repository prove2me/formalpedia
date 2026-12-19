-- Prove2me | Definitions.hex_a5.hex_74.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell014
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell014
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T22:35:25.807481+00:00
-- url     : https://prove2.me/theorems/a574a3f0-cf42-5773-9943-d714a80e4bbc
-- title:
--   Final local support: Cell014
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowFinal/Cell014.lean; Git blob ea555a096abb185334ff5b7c4e1efcd86837a0b9; source SHA-256 a3268db5190db567455f3a85de871291a08585f262a2400eefd0e4e01cc14370; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def theta : Fin 3 → ℚ := ![(202799 / 500000), (428327 / 1000000), (186497 / 1000000)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params0 : LowParameters :=
  ⟨14, 0, .whole, ![(2 / 25), (2 / 25), (21 / 25)], theta, ![(42157 / 100000), (353833 / 1000000), (165663 / 500000), (0 / 1), (0 / 1), (15757 / 125000), (31787 / 200000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params1 : LowParameters :=
  ⟨14, 1, .whole, ![(2 / 25), (2 / 25), (1 / 1)], theta, ![(198187 / 500000), (84423 / 200000), (424557 / 1000000), (0 / 1), (0 / 1), (37191 / 200000), (37191 / 200000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params2 : LowParameters :=
  ⟨14, 2, .whole, ![(8 / 69), (76 / 1725), (1 / 1)], theta, ![(84883 / 200000), (217671 / 500000), (440501 / 1000000), (0 / 1), (0 / 1), (168967 / 1000000), (222963 / 1000000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params3 : LowParameters :=
  ⟨14, 3, .whole, ![(7 / 50), (7 / 50), (18 / 25)], theta, ![(421061 / 1000000), (351681 / 1000000), (257849 / 1000000), (0 / 1), (0 / 1), (28183 / 500000), (6793 / 50000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params4 : LowParameters :=
  ⟨14, 4, .whole, ![(4 / 25), (0 / 1), (21 / 25)], theta, ![(409439 / 1000000), (436169 / 1000000), (149223 / 500000), (0 / 1), (0 / 1), (66339 / 1000000), (166099 / 1000000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params5 : LowParameters :=
  ⟨14, 5, .whole, ![(7 / 25), (0 / 1), (18 / 25)], theta, ![(88103 / 200000), (226941 / 500000), (382779 / 1000000), (0 / 1), (0 / 1), (13173 / 250000), (53607 / 250000), (0 / 1), (7747 / 250000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params6 : LowParameters :=
  ⟨14, 6, .whole, ![(2 / 5), (57 / 1250), (18 / 25)], theta, ![(26531 / 62500), (228229 / 500000), (441669 / 1000000), (0 / 1), (0 / 1), (0 / 1), (50879 / 250000), (0 / 1), (7721 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params7 : LowParameters :=
  ⟨14, 7, .whole, ![(2 / 5), (19 / 125), (1 / 1)], theta, ![(403289 / 1000000), (222687 / 500000), (31857 / 100000), (0 / 1), (0 / 1), (0 / 1), (20019 / 250000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params8 : LowParameters :=
  ⟨14, 8, .whole, ![(2 / 5), (2 / 5), (18 / 25)], theta, ![(442263 / 1000000), (419223 / 1000000), (128911 / 500000), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
def params9 : LowParameters :=
  ⟨14, 9, .whole, ![(2 / 5), (2 / 5), (1 / 1)], theta, ![(236817 / 500000), (487053 / 1000000), (420607 / 1000000), (0 / 1), (0 / 1), (512 / 15625), (16177 / 500000), (0 / 1), (0 / 1)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014


