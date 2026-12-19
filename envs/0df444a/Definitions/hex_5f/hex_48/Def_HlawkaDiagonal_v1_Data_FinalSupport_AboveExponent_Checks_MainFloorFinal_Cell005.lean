-- Prove2me | Definitions.hex_5f.hex_48.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFinal_Cell005
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFinal_Cell005
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T04:25:51.994811+00:00
-- url     : https://prove2.me/theorems/5f4807e9-f3a5-5ac8-b27e-ce8c8e863361
-- title:
--   Final local support: Cell005
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainFloorFinal/Cell005.lean; Git blob 07c97b4e347b45872a3f28f8c99f9a8a035285e7; source SHA-256 bf774a5761489856ae93bc06f228f9f47c718b5d5393e4dc8ff09ed8ba8739a9; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def xyz : Fin 3 → ℚ := ![(1223 / 6250), (277 / 625), (12407 / 25000)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params0 : FloorParameters :=
  ⟨5,0,![(21 / 25), (6 / 25), (19 / 625)],xyz,(118019 / 312500),(55447 / 390625),(1941241 / 7812500)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params1 : FloorParameters :=
  ⟨5,1,![(21 / 25), (6 / 25), (6 / 25)],xyz,(1969 / 5000),(55447 / 390625),(45759 / 312500)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params2 : FloorParameters :=
  ⟨5,2,![(21 / 25), (19 / 50), (19 / 50)],xyz,(419 / 1000),(32368 / 390625),(55167 / 625000)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params3 : FloorParameters :=
  ⟨5,3,![(21 / 25), (12 / 25), (76 / 625)],xyz,(255877 / 625000),(19663 / 390625),(1637203 / 7812500)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params4 : FloorParameters :=
  ⟨5,4,![(21 / 25), (12 / 25), (19 / 50)],xyz,(4293 / 10000),(19663 / 390625),(7454 / 78125)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params5 : FloorParameters :=
  ⟨5,5,![(1 / 1), (6 / 25), (57 / 625)],xyz,(31933 / 78125),(55447 / 390625),(1824973 / 7812500)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params6 : FloorParameters :=
  ⟨5,6,![(1 / 1), (6 / 25), (6 / 25)],xyz,(2101 / 5000),(55447 / 390625),(50359 / 312500)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params7 : FloorParameters :=
  ⟨5,7,![(1 / 1), (19 / 50), (19 / 50)],xyz,(2227 / 5000),(32368 / 390625),(64367 / 625000)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params8 : FloorParameters :=
  ⟨5,8,![(1 / 1), (12 / 25), (114 / 625)],xyz,(275303 / 625000),(19663 / 390625),(1542367 / 7812500)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainFloor
def params9 : FloorParameters :=
  ⟨5,9,![(1 / 1), (12 / 25), (19 / 50)],xyz,(4557 / 10000),(19663 / 390625),(8604 / 78125)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005


