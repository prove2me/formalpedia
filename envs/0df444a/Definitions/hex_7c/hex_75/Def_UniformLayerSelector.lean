-- Prove2me | Definitions.hex_7c.hex_75.Def_UniformLayerSelector
-- name    : UniformLayerSelector
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T00:19:09.050958+00:00
-- url     : https://prove2.me/theorems/7c756923-0847-5f06-a969-0733e434e0eb
-- title:
--   Uniform Hamming-layer selector degree
-- statement:
--   The minimum ordinary total degree of a zero-constant polynomial over F₂ that evaluates to one on every point of a fixed Hamming layer, with no symmetry or multilinearity restriction.
-- source:
--   UniformLayerSelector source package and P06-12:20261218T115851Z:01.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Lucas

namespace UniformLayerSelector
open MvPolynomial

abbrev B := ZMod 2
abbrev Poly (ι : Type) := MvPolynomial ι B

def point {ι : Type} [DecidableEq ι] (S : Finset ι) (i : ι) : B :=
  if i ∈ S then 1 else 0

def OnLayer {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : ℕ) (p : Poly ι) : Prop :=
  ∀ S : Finset ι, S.card = h → eval (point S) p = 1

def ZeroConstant {ι : Type} (p : Poly ι) : Prop := constantCoeff p = 0

def IsLayerSelector {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : ℕ) (p : Poly ι) : Prop := ZeroConstant p ∧ OnLayer h p

def MinimumDegreeClaim (n h : ℕ) : Prop :=
  1 ≤ h ∧ h ≤ n ∧
    ∃ (p : Poly (Fin n)), IsLayerSelector h p ∧
      p.totalDegree = min (2 ^ Nat.factorization h 2) (n - h + 1) ∧
      ∀ q : Poly (Fin n), IsLayerSelector h q →
        min (2 ^ Nat.factorization h 2) (n - h + 1) ≤ q.totalDegree

def Statement : Prop :=
  ∀ n h : ℕ, 1 ≤ h → h ≤ n → MinimumDegreeClaim n h

/-- Checked arithmetic component of the proposed full-layer threshold. -/
def FullLayerThresholdStatement : Prop :=
  ∀ t : ℕ, (Nat.succ Nat.zero) ≤ t →
    min t (Nat.succ Nat.zero) = (Nat.succ Nat.zero)

end UniformLayerSelector


