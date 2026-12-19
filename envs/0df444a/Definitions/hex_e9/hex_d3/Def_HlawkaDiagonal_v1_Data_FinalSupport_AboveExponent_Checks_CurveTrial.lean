-- Prove2me | Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T21:52:20.233769+00:00
-- url     : https://prove2.me/theorems/e9d36e0e-b4bf-564c-9b93-43ada3534ac0
-- title:
--   Final local support: CurveTrial
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/CurveTrial.lean; Git blob aa6d7c005a440e7d6cd2caa469ec9bc3a2d02bee; source SHA-256 8000718d1270a65c6e746b258ef8885ebac7725322d51ac39d458bba71e01c87; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveKnotS : Fin 5 → ℚ := ![41/24,19/10,11/5,13/5,13/4]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveKnotL : Fin 5 → ℚ := ![626/625,9457/10000,8627/10000,383/500,321/500]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveKnotZ : Fin 5 → ℚ := ![1,91/100,83/100,77/100,18/25]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveNext (j : Fin 4) : Fin 5 := ⟨j.val + 1, by omega⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveLeft (j r : Fin 4) : ℚ :=
  curveKnotS j.castSucc + (curveKnotS (curveNext j) - curveKnotS j.castSucc) * r.val / 4
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveRight (j r : Fin 4) : ℚ :=
  curveLeft j r + (curveKnotS (curveNext j) - curveKnotS j.castSucc) / 4
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveTrial (j r : Fin 4) : ℚ :=
  curveKnotZ j.castSucc + (curveKnotZ (curveNext j) - curveKnotZ j.castSucc) * (2 * r.val + 1) / 8
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveValueRat (j : Fin 4) (s : ℚ) : ℚ :=
  curveKnotL j.castSucc + (curveKnotL (curveNext j) - curveKnotL j.castSucc) *
    (1 / s - 1 / curveKnotS j.castSucc) /
    (1 / curveKnotS (curveNext j) - 1 / curveKnotS j.castSucc)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
structure CurveTrialFences where
  zPowLeft : ℚ
  xLeft : ℚ
  root3Left : ℚ
  zPowRight : ℚ
  xRight : ℚ
  root3Right : ℚ
  innerLower : ℚ
  zLower : ℚ
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def positiveRatPowerFence (I : RatBounds) (q L U : ℚ) : Bool :=
  decide (0 < q) && rootFence I q.num.toNat q.den L U
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveCoefficients (j r : Fin 4) (d : CurveTrialFences) : Fin 3 → ℚ :=
  let a := curveLeft j r
  let b := curveRight j r
  let z := curveTrial j r
  let A := a * (2 - curveValueRat j a)
  let B := a * curveValueRat j a
  let C := b * (2 - curveValueRat j b)
  let D := b * curveValueRat j b
  let Y := (2 - z) * d.root3Left / 3
  let V := (2 - z) * d.root3Right / 3
  ![2*a*d.zLower - A*d.xLeft - B*Y,
    (a+b)*d.zLower - (A*d.xRight+C*d.xLeft+B*V+D*Y)/2,
    2*b*d.zLower - C*d.xRight - D*V]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower
def curveRowCheck (j r : Fin 4) (d : CurveTrialFences) : Bool :=
  let a := curveLeft j r
  let b := curveRight j r
  let z := curveTrial j r
  let p0 := a + 1
  let p1 := b + 1
  decide (0<a ∧ a<b ∧ 1/2≤z ∧ z≤1 ∧
    0<curveValueRat j a ∧ curveValueRat j a<2 ∧
    0<curveValueRat j b ∧ curveValueRat j b<2) &&
  positiveRatPowerFence (RatBounds.point z) p0 0 d.zPowLeft &&
  positiveRatPowerFence ⟨2,2+d.zPowLeft⟩ (1/p0) 0 d.xLeft &&
  positiveRatPowerFence (RatBounds.point 3) (1/p0) 0 d.root3Left &&
  positiveRatPowerFence (RatBounds.point z) p1 0 d.zPowRight &&
  positiveRatPowerFence ⟨2,2+d.zPowRight⟩ (1/p1) 0 d.xRight &&
  positiveRatPowerFence (RatBounds.point 3) (1/p1) 0 d.root3Right &&
  positiveRatPowerFence (RatBounds.point ((1-z)/2)) p1 d.innerLower 1 &&
  positiveRatPowerFence ⟨1+2*d.innerLower,3⟩ (1/p1) d.zLower 5 &&
  decide (∀ i : Fin 3, 0 < curveCoefficients j r d i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


