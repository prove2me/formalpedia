-- Prove2me | Definitions.hex_91.hex_3f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFunctional
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFunctional
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T04:55:13.817595+00:00
-- url     : https://prove2.me/theorems/913fec06-5773-5bf4-8495-e5591eece1ee
-- title:
--   Final local support: MainPeakFunctional
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainPeakFunctional.lean; Git blob f537da672efd92600763dfddac0ad1757212ce12; source SHA-256 4f919bb55288a02d4079abe9e8f61001819fc065aecde43d8e649bdcbb139201; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
noncomputable def PeakParameters.realC (P : PeakParameters) (L : ℝ) (j : Fin 4) (i : Fin 3) : ℝ :=
  dddCoefficient (fun j => (P.point j:ℝ)) (fun i => (P.xyz i:ℝ)) L j i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
noncomputable def PeakParameters.bonusFunctional (P : PeakParameters) (t beta : ℝ)
    (i : Fin 3) (j : Fin 4) (y : ℝ) : ℝ :=
  (P.e j:ℝ)*(if i=2 then beta*y^(1+t) else min 1 (y^(1+t)))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
noncomputable def PeakParameters.scalarFunctional (P : PeakParameters) (t L beta : ℝ)
    (i : Fin 3) (j : Fin 4) (y : ℝ) : ℝ :=
  P.realC L j i*y^t-(if j=0 then L else 2-L)*(t*(P.d i:ℝ)+1/10)*y+
    P.bonusFunctional t beta i j y
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
noncomputable def PeakParameters.dFunctional (P : PeakParameters) (t L beta : ℝ)
    (i : Fin 3) (y : ℕ → ℝ) : ℝ :=
  2*(t*(P.d i:ℝ)+1/10)+∑ j : Fin 4,P.scalarFunctional t L beta i j (y j.val)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
noncomputable def PeakParameters.functional (P : PeakParameters) (t L beta fee : ℝ)
    (y : ℕ → ℕ → ℝ) : ℝ :=
  fee+∑ i : Fin 3,P.dFunctional t L beta i (y i.val)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak


