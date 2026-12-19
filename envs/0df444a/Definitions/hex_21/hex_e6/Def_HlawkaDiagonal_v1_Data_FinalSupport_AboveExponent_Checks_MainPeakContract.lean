-- Prove2me | Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T04:49:10.612491+00:00
-- url     : https://prove2.me/theorems/21e6ea7e-65e7-5d7c-af18-e65a28d64f63
-- title:
--   Final local support: MainPeakContract
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainPeakContract.lean; Git blob a0c68ee90987c110fcbe6bdb3644ca2984cab2e2; source SHA-256 3db09ca8d40f5809a89be6cd580b0eaf9b4fb0cf3e55a8bbec48f3bb9c172808; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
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
def peakKnotBeta : Fin 5 → ℚ :=
  ![44539373589/68719476736,46262272393/68719476736,24357933695/34359738368,
    6446935719/8589934592,13844201853/17179869184]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
structure PeakParameters where
  cell : ℕ
  vertex : ℕ
  point : Fin 3 → ℚ
  xyz : Fin 3 → ℚ
  d : Fin 3 → ℚ
  e : Fin 4 → ℚ
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
def PeakParameters.theta (P : PeakParameters) (k : Fin 5) (i : Fin 3) : ℚ :=
  curveKnotL k*P.xyz i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
def PeakParameters.C (P : PeakParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) : ℚ :=
  ![P.theta k i,
    P.point 0*(if i=0 then P.theta k i else 1-P.theta k i),
    P.point 1*(if i=1 then P.theta k i else 1-P.theta k i),
    P.point 2*(if i=2 then P.theta k i else 1-P.theta k i)] j
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
def PeakParameters.multiplier (P : PeakParameters) (k : Fin 5) (i : Fin 3) : ℚ :=
  P.d i/curveKnotS k+1/10
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
def PeakParameters.fee (P : PeakParameters) (k : Fin 5) : ℚ :=
  mainKnotFee curveKnotL k*(∑ i : Fin 3,P.xyz i*((∑ j : Fin 3,P.point j)-P.point i))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
def PeakParameters.scalar (P : PeakParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    RequestSignature :=
  ⟨mainKnotK k,mainKnotR k,P.C k j i,
    (if j=0 then curveKnotL k else 2-curveKnotL k)*P.multiplier k i,
    P.e j*(if i=2 then peakKnotBeta k else 1),0,(if j=0 then 2 else mainInputCap k),
    (if i=2 then .plain else .capped)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
def PeakParameters.branch (P : PeakParameters) (k : Fin 5) (i : Fin 3) : BranchSignature :=
  ⟨2*P.multiplier k i,List.ofFn (fun j : Fin 4 => P.scalar k j i)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
def PeakParameters.expectedSignature (P : PeakParameters) (k : Fin 5) : RowSignature :=
  ⟨P.fee k,(2-curveKnotL k)*(∑ i : Fin 3,P.point i)+curveKnotL k+(∑ j : Fin 4,P.e j),
    List.ofFn (fun i : Fin 3 => [P.branch k i])⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
def PeakParameters.Admissible (P : PeakParameters) : Prop :=
  (∀ i,0 ≤ P.xyz i) ∧ (∀ k i,P.theta k i ∈ Set.Icc (0:ℚ) 1) ∧
    (∀ i,0 ≤ P.d i) ∧ (∀ i j,2*P.d i ≤ 3*P.d j) ∧ (∀ j,0 ≤ P.e j) ∧
    (∀ i,P.point i ∈ Set.Icc (19/50:ℚ) 1) ∧ 1 ≤ ∑ i,P.point i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
instance (P : PeakParameters) : Decidable P.Admissible := by
  unfold PeakParameters.Admissible
  infer_instance

def PeakParameters.check (P : PeakParameters) (k : Fin 5) (R : Row) : Bool :=
  decide (P.Admissible ∧ rowSignature R=P.expectedSignature k)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak


