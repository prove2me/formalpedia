-- Prove2me | Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T22:26:44.950431+00:00
-- url     : https://prove2.me/theorems/4564b1f2-91e5-5998-8184-d01360848ad9
-- title:
--   Final local support: MainLowContract
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowContract.lean; Git blob 9ed6ee8534f981902eed7873f86dbe5e83754a17; source SHA-256 d29037df2546e9fb554fcedb7827bbbae111bb4c5c56bdd3bdecd4e884c4a306; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
structure RequestSignature where
  k : ℕ
  r : ℕ
  c : ℚ
  d : ℚ
  e : ℚ
  lo : ℚ
  hi : ℚ
  mode : ScalarMode
  deriving DecidableEq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
structure BranchSignature where
  offset : ℚ
  requests : List RequestSignature
  deriving DecidableEq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
structure RowSignature where
  fee : ℚ
  target : ℚ
  columns : List (List BranchSignature)
  deriving DecidableEq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def requestSignature (R : ScalarRequest) : RequestSignature :=
  ⟨R.k, R.r, R.c, R.d, R.e, R.lo, R.hi, R.mode⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def branchSignature (B : Branch) : BranchSignature :=
  ⟨B.offset, B.requests.map requestSignature⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def rowSignature (R : Row) : RowSignature :=
  ⟨R.fee, R.target, R.columns.map (fun c => c.branches.map branchSignature)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
inductive ProjectionKind where
  | low
  | high
  | whole
  deriving DecidableEq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
structure LowParameters where
  cell : ℕ
  vertex : ℕ
  kind : ProjectionKind
  point : Fin 3 → ℚ
  theta : Fin 3 → ℚ
  weights : Fin 9 → ℚ
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.e (P : LowParameters) : Fin 4 → ℚ :=
  ![P.weights 4, P.weights 5, P.weights 6, P.weights 7]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.u (P : LowParameters) : ℚ := P.weights 8
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.C (P : LowParameters) (j : Fin 4) (i : Fin 3) : ℚ :=
  ![P.theta i, P.point 0 * (if i = 0 then P.theta i else 1 - P.theta i),
    P.point 1 * (if i = 1 then P.theta i else 1 - P.theta i),
    P.point 2 * (if i = 2 then P.theta i else 1 - P.theta i) + P.u] j
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def knotS (knot : ℕ) : ℚ := if knot = 0 then 17 / 10 else 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def knotL (knot : ℕ) : ℚ := if knot = 0 then 20057 / 20000 else 18347 / 20000
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def knotK (knot : ℕ) : ℕ := if knot = 0 then 17 else 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def knotR (knot : ℕ) : ℕ := if knot = 0 then 10 else 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.endpoints (P : LowParameters) : Fin 2 → ℚ :=
  match P.kind with
  | .low => ![0, 1 / 9]
  | .high => ![1 / 9, 1]
  | .whole => ![0, 1]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.scalar (P : LowParameters) (knot : ℕ)
    (j : Fin 4) (i : Fin 3) (D lo hi : ℚ) : RequestSignature :=
  ⟨knotK knot, knotR knot, P.C j i,
    (if j = 0 then knotL knot else 2 - knotL knot) * D, P.e j, lo, hi, .capped⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.dBranch (P : LowParameters) (knot : ℕ) (i : Fin 3) (d : ℚ) : BranchSignature :=
  let D := d / knotS knot
  ⟨2 * D, List.ofFn (fun j : Fin 4 => P.scalar knot j i D 0 (if j = 0 then 2 else 1))⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.tBranch (P : LowParameters) (knot : ℕ) (rho : ℚ) : BranchSignature :=
  if rho = 1 then
    ⟨(∑ j : Fin 4, P.C j 2) - 2 * P.C 3 2 + P.e 0 + P.e 1 + P.e 2, []⟩
  else
    let D := (if rho = 0 then P.weights 2 else P.weights 3) / knotS knot
    let lower := if rho = 0 then 0 else (1 - (11 / 5 : ℚ) * (1 / knotS knot - 1 / 2)) / 3
    ⟨(2 + (2 - knotL knot) * rho) * D - P.C 3 2 * lower,
      List.ofFn (fun j : Fin 3 => P.scalar knot j.castSucc 2 D rho 1)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.expectedSignature (P : LowParameters) (knot : ℕ) : RowSignature :=
  let S := ∑ j : Fin 3, P.point j
  let eps : ℚ := 9 / 2500
  ⟨0, (2 - knotL knot - eps) * S + knotL knot + eps + (∑ j : Fin 4, P.e j) + P.u,
    [[P.dBranch knot 0 (P.weights 0)], [P.dBranch knot 1 (P.weights 1)],
      [P.tBranch knot (P.endpoints 0), P.tBranch knot (P.endpoints 1)]]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
def LowParameters.Admissible (P : LowParameters) : Prop :=
  (∀ j, P.theta j ∈ Set.Icc (0 : ℚ) 1) ∧ (∀ j, 0 ≤ P.weights j) ∧
    P.weights 0 ≤ 1 ∧ P.weights 1 ≤ 1 ∧
    (∀ j, P.point j ∈ Set.Icc (0 : ℚ) 1) ∧ 1 ≤ ∑ j, P.point j
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
instance (P : LowParameters) : Decidable P.Admissible := by
  unfold LowParameters.Admissible
  infer_instance

def LowParameters.check (P : LowParameters) (knot : ℕ) (R : Row) : Bool :=
  decide (P.Admissible ∧ knot < 2 ∧ rowSignature R = P.expectedSignature knot)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow


