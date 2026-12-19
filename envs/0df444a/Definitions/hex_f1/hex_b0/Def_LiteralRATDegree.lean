-- Prove2me | Definitions.hex_f1.hex_b0.Def_LiteralRATDegree
-- name    : LiteralRATDegree
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:51:12.630329+00:00
-- url     : https://prove2.me/theorems/f1b01c3f-e572-589e-9fa0-6d3437d0bfa8
-- title:
--   Paired polynomial-coordinate updates over F₂
-- statement:
--   A pair of polynomial coordinates at depth zero updates fresh pivots u₀,v₀ with a common variable t. At depth n+1 each fresh pivot p is updated to p+(1+p)UₙVₙ. The specialization sends every pivot to zero and leaves t as a polynomial variable.
-- source:
--   Polynomial recurrence from P06-12:20261218T131851Z:01, .github/research/problems/problem:millennium-p-vs-np/artifacts/p06-campaign-20261210/SEATS/P06-12/events/20261218T131851Z.json, branch snapshot a3c2f421b33a5f8aabbd7b62c85e00a8b1682f79. Only the ordinary-polynomial recurrence and degree lower bound are formalized here.

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace LiteralRATDegree
open MvPolynomial

abbrev K := ZMod 2
abbrev Poly := MvPolynomial (Sum Nat Unit) K
abbrev RestrictedPoly := MvPolynomial Unit K

def rawPivot (n : Nat) (side : Bool) : Poly := X (.inl (2 * n + if side then 1 else 0))
def rawT : Poly := X (.inr ())

def pairCoordinate (n : Nat) (side : Bool) : Poly :=
  match n with
  | 0 => rawPivot 0 side + (1 + rawPivot 0 side) * rawT
  | k + 1 => rawPivot (k + 1) side + (1 + rawPivot (k + 1) side) *
      (pairCoordinate k false * pairCoordinate k true)

def coordinate (n : Nat) : Poly := pairCoordinate n false

def zeroPivots : (Sum Nat Unit) → RestrictedPoly
  | .inl _ => 0
  | .inr _ => X ()

def trigger (n : Nat) : Poly :=
  match n with
  | 0 => rawT
  | k + 1 => pairCoordinate k false * pairCoordinate k true

def Statement : Prop := ∀ d : Nat,
  (∀ side : Bool, aeval zeroPivots (pairCoordinate d side) = (X () : RestrictedPoly) ^ (2 ^ d)) ∧
  2 ^ d ≤ (coordinate d).totalDegree

end LiteralRATDegree


