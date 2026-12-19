-- Prove2me | Definitions.hex_9a.hex_15.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherChargeData
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherChargeData
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T04:18:08.322781+00:00
-- url     : https://prove2.me/theorems/9a15088e-318e-554c-97a9-e544514ab29a
-- title:
--   Final local support: HigherChargeData
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/HighFinal/HigherChargeData.lean; Git blob 956d0e26aad49d7e2d858822ff991cb9a210e5bd; source SHA-256 af44180655f5e9d0bd15ec8dd72f2b09172688460a1cfb45a825a534708251f2; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
structure ChargeUpper where
  x : ℚ
  q : ℚ
  L : ℚ
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
structure ChargeGap where
  x : ℚ
  q : ℚ
  D : ℚ
  high : RatBounds
  low : RatBounds
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
def chargeUppers : List ChargeUpper := [
  ⟨(229 / 250), (76 / 51), (439 / 500)⟩,
  ⟨(181 / 200), (31 / 21), (867 / 1000)⟩,
  ⟨(1777 / 2000), (16 / 11), (849 / 1000)⟩,
  ⟨(8627 / 10000), (17 / 12), (8113 / 10000)⟩,
  ⟨(811 / 1000), (18 / 13), (3 / 4)⟩,
  ⟨(383 / 500), (19 / 14), (7 / 10)⟩,
  ⟨(723 / 1000), (17 / 13), (7 / 10)⟩]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
def chargeGaps : List ChargeGap := [
  ⟨(229 / 250), (76 / 51), (51 / 10000), ⟨(1127717 / 1000000), (563859 / 500000)⟩, ⟨(438719 / 500000), (877439 / 1000000)⟩⟩,
  ⟨(181 / 200), (31 / 21), (3 / 500), ⟨(1143359 / 1000000), (3573 / 3125)⟩, ⟨(215747 / 250000), (862989 / 1000000)⟩⟩,
  ⟨(1777 / 2000), (16 / 11), (39 / 5000), ⟨(1166211 / 1000000), (291553 / 250000)⟩, ⟨(168403 / 200000), (26313 / 31250)⟩⟩,
  ⟨(8627 / 10000), (17 / 12), (11 / 1000), ⟨(1199931 / 1000000), (299983 / 250000)⟩, ⟨(202803 / 250000), (811213 / 1000000)⟩⟩,
  ⟨(811 / 1000), (18 / 13), (19 / 1000), ⟨(63543 / 50000), (1270861 / 1000000)⟩, ⟨(748219 / 1000000), (37411 / 50000)⟩⟩,
  ⟨(383 / 500), (17 / 13), (11 / 500), ⟨(1316473 / 1000000), (658237 / 500000)⟩, ⟨(352839 / 500000), (705679 / 1000000)⟩⟩]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
def chargeUpperCheck (R : ChargeUpper) : Bool :=
  decide (0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q) &&
    rootFence (RatBounds.point R.x) R.q.num.natAbs R.q.den 0 R.L
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
def chargeGapCheck (R : ChargeGap) : Bool :=
  (decide (0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q ∧ 2 + R.D ≤ R.high.lo + R.low.lo) &&
    rootFence (RatBounds.point (2 - R.x)) R.q.num.natAbs R.q.den R.high.lo R.high.hi) &&
    rootFence (RatBounds.point R.x) R.q.num.natAbs R.q.den R.low.lo R.low.hi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal


