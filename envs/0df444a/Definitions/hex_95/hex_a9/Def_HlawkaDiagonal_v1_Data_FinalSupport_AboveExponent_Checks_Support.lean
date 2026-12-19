-- Prove2me | Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T22:21:07.846473+00:00
-- url     : https://prove2.me/theorems/95a98bb2-a6e8-51f4-ab63-2dc1f8e6b566
-- title:
--   Final local support: Support
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/Support.lean; Git blob 1a4029618185414ef22e7438c0879410162260b7; source SHA-256 459e6138d4c48d868b033433f61642c2f637885d5831890b522e52dec0c0afd9; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

structure Quad where
  u : ℚ
  v : ℚ
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def qr (a : ℚ) : Quad := ⟨a, 0⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def qa (x y : Quad) : Quad := ⟨x.u + y.u, x.v + y.v⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def qn (x : Quad) : Quad := ⟨-x.u, -x.v⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def qs (x y : Quad) : Quad := qa x (qn y)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def qc (a : ℚ) (x : Quad) : Quad := ⟨a * x.u, a * x.v⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def qm (J : ℚ) (x y : Quad) : Quad :=
  ⟨x.u * y.u + x.v * y.v * J, x.u * y.v + x.v * y.u⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def qp (J : ℚ) (x : Quad) : ℕ → Quad
  | 0 => qr 1
  | n + 1 => qm J (qp J x n) x
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def qnn (J : ℚ) (x : Quad) : Bool :=
  if J = 0 ∨ x.v = 0 then decide (0 ≤ x.u)
  else if 0 ≤ x.u then
    if 0 ≤ x.v then true else decide (J * x.v ^ 2 ≤ x.u ^ 2)
  else if 0 ≤ x.v then decide (x.u ^ 2 ≤ J * x.v ^ 2) else false
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def pointOK (k r : ℕ) (c d e B J : ℚ) (y : Quad) : Bool :=
  let v := qa (qr B) (qc d y)
  let w := qa (qr c) (qc e y)
  qnn J y && (qnn J v && (qnn J w && qnn J (qs (qp J v k) (qm J (qp J w k) (qp J y r)))))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def coefA (r : ℕ) (d e : ℚ) : ℚ := (r : ℚ) * d * e
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def coefB (k r : ℕ) (c d e B : ℚ) : ℚ :=
  ((k : ℚ) + (r : ℚ)) * e * B - ((k : ℚ) - (r : ℚ)) * d * c
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def coefG (r : ℕ) (c B : ℚ) : ℚ := (r : ℚ) * c * B
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def candidateOK (k r : ℕ) (c d e L H B J : ℚ) (y : Quad) : Bool :=
  if qnn J (qs (qr L) y) || qnn J (qs y (qr H)) then true
  else pointOK k r c d e B J y
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def scalarGuards (k r : ℕ) (c d e L H : ℚ) : Bool :=
  decide (0 < r ∧ r < k ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ L ∧ L ≤ H)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- The complete exact quotient test, with a signed proposed upper bound. -/
def plainCheck (k r : ℕ) (c d e L H B : ℚ) : Bool :=
  scalarGuards k r c d e L H &&
    (pointOK k r c d e B 0 (qr L) && (pointOK k r c d e B 0 (qr H) &&
      if L = H then true
      else if L = 0 ∧ B = 0 then decide (c = 0)
      else if B + d * L = 0 then true
      else
        let a := coefA r d e
        let b := coefB k r c d e B
        let g := coefG r c B
        if b < 0 ∧ 0 < g then
          if a = 0 then candidateOK k r c d e L H B 0 (qr (g / (-b)))
          else
            let J := b ^ 2 - 4 * a * g
            if 0 < J then
              candidateOK k r c d e L H B J ⟨-b / (2 * a), -1 / (2 * a)⟩
            else true
        else true))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- The uncapped scalar contribution. -/
noncomputable def plainValue (k r : ℕ) (c d e : ℚ) (y : ℝ) : ℝ :=
  ((c : ℝ) + (e : ℝ) * y) * y ^ ((r : ℝ) / (k : ℝ)) - (d : ℝ) * y
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- Split the capped bonus at the closed point one; the shifted bound stays signed. -/
def cappedCheck (k r : ℕ) (c d e L H B : ℚ) : Bool :=
  scalarGuards k r c d e L H &&
    if H ≤ 1 then plainCheck k r c d e L H B
    else if 1 ≤ L then plainCheck k r c d 0 L H (B - e)
    else plainCheck k r c d e L 1 B && plainCheck k r c d 0 1 H (B - e)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- The scalar contribution with a bonus capped at one. -/
noncomputable def cappedValue (k r : ℕ) (c d e : ℚ) (y : ℝ) : ℝ :=
  (c : ℝ) * y ^ ((r : ℝ) / (k : ℝ)) - (d : ℝ) * y +
    (e : ℝ) * min 1 (y ^ (1 + (r : ℝ) / (k : ℝ)))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- Both shared scalar classes use the same quotient engine. -/
inductive ScalarMode where
  | plain
  | capped
  deriving DecidableEq, Repr, Inhabited
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- Every numerical hypothesis is part of the exact scalar check. -/
structure ScalarRequest where
  k : ℕ
  r : ℕ
  c : ℚ
  d : ℚ
  e : ℚ
  lo : ℚ
  hi : ℚ
  bound : ℚ
  mode : ScalarMode
  deriving DecidableEq, Repr, Inhabited
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def ScalarRequest.check (R : ScalarRequest) : Bool :=
  match R.mode with
  | .plain => plainCheck R.k R.r R.c R.d R.e R.lo R.hi R.bound
  | .capped => cappedCheck R.k R.r R.c R.d R.e R.lo R.hi R.bound
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

noncomputable def ScalarRequest.value (R : ScalarRequest) (y : ℝ) : ℝ :=
  match R.mode with
  | .plain => plainValue R.k R.r R.c R.d R.e y
  | .capped => cappedValue R.k R.r R.c R.d R.e y
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- A literal signed offset and independently variable scalar arguments. -/
structure Branch where
  offset : ℚ
  requests : List ScalarRequest
  deriving DecidableEq, Repr, Inhabited
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def Branch.bound (B : Branch) : ℚ := B.offset + (B.requests.map ScalarRequest.bound).sum
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def Branch.check (B : Branch) : Bool := B.requests.all ScalarRequest.check
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def Branch.request (B : Branch) (i : ℕ) : ScalarRequest := B.requests.getD i default
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

noncomputable def Branch.value (B : Branch) (y : ℕ → ℝ) : ℝ :=
  (B.offset : ℝ) + ∑ i ∈ Finset.range B.requests.length, (B.request i).value (y i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def maximum : List ℚ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: bs => max a (maximum (b :: bs))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- A column's alternatives must be nonempty; their maximum is taken before the row sum. -/
structure Column where
  branches : List Branch
  deriving DecidableEq, Repr, Inhabited
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def Column.check (C : Column) : Bool := decide (C.branches ≠ []) && C.branches.all Branch.check
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def Column.bound (C : Column) : ℚ := maximum (C.branches.map Branch.bound)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def Column.branch (C : Column) (i : ℕ) : Branch := C.branches.getD i default
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

/-- Geometry and coverage are not part of a numerical support row. -/
structure Row where
  fee : ℚ
  target : ℚ
  columns : List Column
  deriving DecidableEq, Repr, Inhabited
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def Row.column (R : Row) (i : ℕ) : Column := R.columns.getD i default
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

def Row.check (R : Row) : Bool :=
  R.columns.all Column.check && decide (R.fee + (R.columns.map Column.bound).sum < R.target)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support

noncomputable def Row.value (R : Row) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ) : ℝ :=
  (R.fee : ℝ) + ∑ i ∈ Finset.range R.columns.length,
    ((R.column i).branch (choose i)).value (y i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support


