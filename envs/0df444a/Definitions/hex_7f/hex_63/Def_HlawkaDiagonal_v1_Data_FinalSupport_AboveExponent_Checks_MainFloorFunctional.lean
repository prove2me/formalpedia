-- Prove2me | Definitions.hex_7f.hex_63.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T04:31:08.525368+00:00
-- url     : https://prove2.me/theorems/7f63d096-928c-5ac1-9297-49e1ddf608ee
-- title:
--   Final local support: MainFloorFunctional
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainFloorFunctional.lean; Git blob 32e4771116b836ed7c1413c7c64e8a68206b0f6d; source SHA-256 66d7f0d22e9c4f60d1c35d4ac2a709d333bc8de14da1426d1ba28f6e362310e2; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
noncomputable def floorKnotT (k : Fin 5) : ℝ := (mainKnotR k:ℝ)/(mainKnotK k:ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def floorChoose (_ : ℕ) : ℕ := 0
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
noncomputable def FloorParameters.realC (P : FloorParameters) (g : ℝ) (j : Fin 4) (i : Fin 3) : ℝ :=
  ![g*(P.xyz i:ℝ),
    (P.point 0:ℝ)*(if i=0 then g*(P.xyz i:ℝ) else 1-g*(P.xyz i:ℝ)),
    (P.point 1:ℝ)*(if i=1 then g*(P.xyz i:ℝ) else 1-g*(P.xyz i:ℝ)),
    (P.point 2:ℝ)*(if i=2 then g*(P.xyz i:ℝ) else 1-g*(P.xyz i:ℝ))] j
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
noncomputable def FloorParameters.scalarFunctional (P : FloorParameters)
    (t L g : ℝ) (i : Fin 3) (j : Fin 4) (y : ℝ) : ℝ :=
  (P.realC g j i+(P.bonus j:ℝ)*y)*y^t-
    (if j=0 then L else 2-L)*(t*(P.d:ℝ)+1/20)*y
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
noncomputable def FloorParameters.dFunctional (P : FloorParameters)
    (t L g : ℝ) (i : Fin 3) (y : ℕ → ℝ) : ℝ :=
  2*(t*(P.d:ℝ)+1/20)+∑ j : Fin 4,P.scalarFunctional t L g i j (y j.val)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
noncomputable def FloorParameters.functional (P : FloorParameters)
    (t L g fee : ℝ) (y : ℕ → ℕ → ℝ) : ℝ :=
  fee+∑ i : Fin 3,P.dFunctional t L g i (y i.val)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor


