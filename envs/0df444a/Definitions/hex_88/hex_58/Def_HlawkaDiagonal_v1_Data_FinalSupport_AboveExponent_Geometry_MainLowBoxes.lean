-- Prove2me | Definitions.hex_88.hex_58.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowBoxes
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowBoxes
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T21:51:57.956348+00:00
-- url     : https://prove2.me/theorems/88580cf0-4a8b-5cd0-b263-1a87d0367ef0
-- title:
--   Final local support: MainLowBoxes
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/MainLowBoxes.lean; Git blob 5d88eaaf52ba8efaca26d81a6e0ac78f803e28d9; source SHA-256 38d16351000a10e758ef9716a10e012f02042771e5bcddc42b155dd537e64ad2; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

structure MainLowBox where
  tag : ℕ
  alo : ℚ
  ahi : ℚ
  blo : ℚ
  bhi : ℚ
  mlo : ℚ
  mhi : ℚ
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

def MainLowBox.Contains (B : MainLowBox) (a b m rho : ℝ) : Prop :=
  (B.alo : ℝ) ≤ a ∧ a ≤ (B.ahi : ℝ) ∧ (B.blo : ℝ) ≤ b ∧ b ≤ (B.bhi : ℝ) ∧
    (B.mlo : ℝ) ≤ m ∧ m ≤ (B.mhi : ℝ) ∧
    (if B.tag = 0 then 0 ≤ rho ∧ rho ≤ 1 / 9 else
      if B.tag = 1 then 1 / 9 ≤ rho ∧ rho ≤ 1 else 0 ≤ rho ∧ rho ≤ 1)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

def mainLowBoxes : Fin 21 → MainLowBox :=
  ![⟨0, (0 / 1), (16 / 25), (0 / 1), (16 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (16 / 25), (21 / 25), (0 / 1), (19 / 50), (0 / 1), (23 / 50)⟩,
    ⟨0, (16 / 25), (21 / 25), (19 / 50), (16 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (16 / 25), (21 / 25), (16 / 25), (21 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (21 / 25), (1 / 1), (0 / 1), (6 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (21 / 25), (1 / 1), (6 / 25), (12 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (21 / 25), (1 / 1), (12 / 25), (18 / 25), (0 / 1), (23 / 50)⟩,
    ⟨0, (21 / 25), (1 / 1), (18 / 25), (1 / 1), (0 / 1), (23 / 50)⟩,
    ⟨1, (0 / 1), (3 / 5), (0 / 1), (3 / 5), (0 / 1), (23 / 50)⟩,
    ⟨1, (3 / 5), (1 / 1), (0 / 1), (6 / 25), (0 / 1), (23 / 50)⟩,
    ⟨1, (3 / 5), (1 / 1), (6 / 25), (43 / 100), (0 / 1), (23 / 50)⟩,
    ⟨1, (3 / 5), (1 / 1), (43 / 100), (63 / 100), (0 / 1), (23 / 50)⟩,
    ⟨1, (3 / 5), (1 / 1), (63 / 100), (1 / 1), (0 / 1), (23 / 50)⟩,
    ⟨2, (0 / 1), (2 / 5), (0 / 1), (2 / 5), (23 / 50), (18 / 25)⟩,
    ⟨2, (0 / 1), (2 / 5), (0 / 1), (2 / 5), (18 / 25), (1 / 1)⟩,
    ⟨2, (2 / 5), (13 / 20), (0 / 1), (8 / 25), (23 / 50), (18 / 25)⟩,
    ⟨2, (2 / 5), (13 / 20), (0 / 1), (8 / 25), (18 / 25), (1 / 1)⟩,
    ⟨2, (2 / 5), (13 / 20), (8 / 25), (13 / 20), (23 / 50), (1 / 1)⟩,
    ⟨2, (13 / 20), (1 / 1), (0 / 1), (23 / 100), (23 / 50), (1 / 1)⟩,
    ⟨2, (13 / 20), (1 / 1), (23 / 100), (13 / 25), (23 / 50), (1 / 1)⟩,
    ⟨2, (13 / 20), (1 / 1), (13 / 25), (1 / 1), (23 / 50), (1 / 1)⟩]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry


