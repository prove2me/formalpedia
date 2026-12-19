-- Prove2me | Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T23:56:49.806266+00:00
-- url     : https://prove2.me/theorems/6a3c7012-1f11-56e8-a4fe-777e3a718260
-- title:
--   Final local support: MainLowFunctional
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowFunctional.lean; Git blob 6dafb6b69d3c93edb817c270c48650596cf4568f; source SHA-256 9514c7cbe4653195fbdba315b1125b83463d1ae72954d048a8a4d1a35f2632a6; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_02.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowScalarFunctional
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

noncomputable def LowParameters.dFunctional (P : LowParameters)
    (t : ℝ) (i : Fin 3) (d : ℝ) (y : ℕ → ℝ) : ℝ :=
  2 * t * d + ∑ j : Fin 4, P.scalarFunctional t i d j (y j.val)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

noncomputable def LowParameters.tFunctional (P : LowParameters)
    (t : ℝ) (rho : ℚ) (y : ℕ → ℝ) : ℝ :=
  if rho = 1 then
    (∑ j : Fin 4, (P.C j 2 : ℝ)) - 2 * (P.C 3 2 : ℝ) +
      (P.e 0 : ℝ) + (P.e 1 : ℝ) + (P.e 2 : ℝ)
  else
    let d : ℝ := (if rho = 0 then P.weights 2 else P.weights 3 : ℚ)
    let lower : ℝ := if rho = 0 then 0 else (1 - (11 / 5 : ℝ) * (t - 1 / 2)) / 3
    (2 * t + ((10253 / 20000 : ℝ) * t + 57 / 200) * (rho : ℝ)) * d -
      (P.C 3 2 : ℝ) * lower +
      ∑ j : Fin 3, P.scalarFunctional t 2 d j.castSucc (y j.val)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

noncomputable def LowParameters.functional (P : LowParameters)
    (t : ℝ) (b : Fin 2) (y : ℕ → ℕ → ℝ) : ℝ :=
  P.dFunctional t 0 (P.weights 0 : ℝ) (y 0) +
    P.dFunctional t 1 (P.weights 1 : ℝ) (y 1) +
    P.tFunctional t (P.endpoints b) (y 2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow


