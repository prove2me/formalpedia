-- Prove2me | Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T04:22:38.080996+00:00
-- url     : https://prove2.me/theorems/8f62f807-c14c-5f27-ae84-0c6280f4e694
-- title:
--   Final local support: MainFloorContract
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainFloorContract.lean; Git blob 7521c218f7cb7ec9c383eff4591c66af6c6c7182; source SHA-256 e60791784f4134845159c455a0831f1fd486f05c89a3b578ef5466185223ace1; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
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
def mainKnotK : Fin 5 → ℕ := ![41,19,11,13,13]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def mainKnotR : Fin 5 → ℕ := ![24,10,5,5,4]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def floorKnotG : Fin 5 → ℚ := ![1,19/20,17/20,3/4,31/50]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def mainInputCap : Fin 5 → ℚ :=
  ![1,1,1/(2-(9457/10000)),1/(2-(8627/10000)),1/(2-(383/500))]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def twoKnotFee (h H : ℚ) : ℚ := (h-H)^2/(8*min h H)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def mainKnotFee (g : Fin 5 → ℚ) : Fin 5 → ℚ :=
  ![twoKnotFee (g 0) (g 1),
    max (twoKnotFee (g 1) (g 0)) (twoKnotFee (g 1) (g 2)),
    max (twoKnotFee (g 2) (g 1)) (twoKnotFee (g 2) (g 3)),
    max (twoKnotFee (g 3) (g 2)) (twoKnotFee (g 3) (g 4)),
    twoKnotFee (g 4) (g 3)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
structure FloorParameters where
  cell : ℕ
  vertex : ℕ
  point : Fin 3 → ℚ
  xyz : Fin 3 → ℚ
  d : ℚ
  e : ℚ
  f : ℚ
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.theta (P : FloorParameters) (k : Fin 5) (i : Fin 3) : ℚ :=
  floorKnotG k * P.xyz i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.C (P : FloorParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) : ℚ :=
  ![P.theta k i,
    P.point 0*(if i=0 then P.theta k i else 1-P.theta k i),
    P.point 1*(if i=1 then P.theta k i else 1-P.theta k i),
    P.point 2*(if i=2 then P.theta k i else 1-P.theta k i)] j
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.bonus (P : FloorParameters) : Fin 4 → ℚ := ![0,0,P.e,P.f]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.multiplier (P : FloorParameters) (k : Fin 5) : ℚ :=
  P.d/curveKnotS k+1/20
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.fee (P : FloorParameters) (k : Fin 5) : ℚ :=
  mainKnotFee floorKnotG k * (∑ i : Fin 3, P.xyz i*((∑ j : Fin 3,P.point j)-P.point i))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.scalar (P : FloorParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    RequestSignature :=
  ⟨mainKnotK k,mainKnotR k,P.C k j i,
    (if j=0 then curveKnotL k else 2-curveKnotL k)*P.multiplier k,
    P.bonus j,0,(if j=0 then 2 else mainInputCap k),.plain⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.branch (P : FloorParameters) (k : Fin 5) (i : Fin 3) : BranchSignature :=
  ⟨2*P.multiplier k,List.ofFn (fun j : Fin 4 => P.scalar k j i)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.expectedSignature (P : FloorParameters) (k : Fin 5) : RowSignature :=
  ⟨P.fee k,(2-curveKnotL k)*(∑ i : Fin 3,P.point i)+curveKnotL k+P.e+P.f,
    List.ofFn (fun i : Fin 3 => [P.branch k i])⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
def FloorParameters.Admissible (P : FloorParameters) : Prop :=
  (∀ i,0 ≤ P.xyz i) ∧ (∀ k i,P.theta k i ∈ Set.Icc (0:ℚ) 1) ∧
    0 ≤ P.d ∧ 0 ≤ P.e ∧ 0 ≤ P.f ∧
    (∀ i,P.point i ∈ Set.Icc (0:ℚ) 1) ∧ 1 ≤ ∑ i,P.point i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
instance (P : FloorParameters) : Decidable P.Admissible := by
  unfold FloorParameters.Admissible
  infer_instance

def FloorParameters.check (P : FloorParameters) (k : Fin 5) (R : Row) : Bool :=
  decide (P.Admissible ∧ rowSignature R=P.expectedSignature k)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor


