-- Prove2me | Definitions.hex_a6.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T21:51:56.527584+00:00
-- url     : https://prove2.me/theorems/a6da2f92-c572-5553-a881-46e428b24065
-- title:
--   Final local support: AllRow
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/AllRow.lean; Git blob 5ce2db76b68835893dd5b97a53834082b092727f; source SHA-256 b22c0d5639210638c52d4d490198b8e0040dce39646437d21142c79699c79366; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- The sum of the three entries of a scalar row. -/
noncomputable def scalarTotal (r : Fin 3 → ℝ) : ℝ := ∑ i, r i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- The scalar pair opposite an input. -/
noncomputable def scalarPair (r : Fin 3 → ℝ) (i : Fin 3) : ℝ := scalarTotal r - r i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- Append a scalar entry with the prescribed power-mass parameter. -/
noncomputable def appendedCoordinate {n : ℕ} (p : ℝ) (v : Fin n → ℝ) (a t : ℝ) :
    Fin (n + 1) → ℝ := Fin.cons (t ^ (1 / p) * a) v
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- The scalar extension of an actual vector norm. -/
noncomputable def appendedNorm (p N a t : ℝ) : ℝ := (N ^ p + t * |a| ^ p) ^ (1 / p)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- The actual-norm scalar form, retaining the denominator of the total. -/
noncomputable def rowForm {n : ℕ} (p ell : ℝ) (X : Fin 3 → Fin n → ℝ)
    (r : Fin 3 → ℝ) : ℝ :=
  (2 - ell) * (∑ i, |r i| ^ p / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) ^ (p - 1)) +
    ell * (|scalarTotal r| ^ p / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) ^ (p - 1)) -
      ∑ i, |scalarPair r i| ^ p / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) ^ (p - 1)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry


