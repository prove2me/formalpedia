-- Prove2me | Definitions.hex_c2.hex_32.Def_P06_IteratedMycielskiGuardModel
-- name    : P06_IteratedMycielskiGuardModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T23:45:24.249686+00:00
-- url     : https://prove2.me/theorems/c2324fbe-f84d-52c2-8d6d-daf6f0be9508
-- title:
--   Iterated first-apex guard polynomial model
-- statement:
--   Ordinary F2 multivariate polynomials for per-stage deleted-color apex coverage and guards, together with their first-apex expansion across any finite number of stages.
-- source:
--   Iterated algebraic composition of ordered first-true apex guards.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace P06IteratedMycielskiGuard

abbrev P := MvPolynomial Nat (ZMod 2)

def guardPrefix (w : Nat → P) (a : Nat) : P :=
  ∏ d ∈ Finset.range a, (1 + w d)

def apexGuard (w : Nat → P) (a : Nat) : P :=
  w a * guardPrefix w a

def apexCoverage (q : Nat) (w : Nat → P) : P :=
  ∏ a ∈ Finset.range q, (1 + w a)

def guardSum (q : Nat) (w : Nat → P) : P :=
  ∑ a ∈ Finset.range q, apexGuard w a

/-- The target color count at iterative stage `t` (three initially, increasing
by one at each Mycielski step). -/
def colorCount (t : Nat) : Nat := t + 3

/-- The all-non-apex branch through the first `t` stages. -/
def iteratedCoverage (t : Nat) (w : Nat → Nat → P) : P :=
  ∏ s ∈ Finset.range t, apexCoverage (colorCount s + 1) (w s)

/-- The first stage and color at which the apex is selected, with every earlier
stage taking its all-non-apex branch. -/
def iteratedFirstApex (t : Nat) (w : Nat → Nat → P) : P :=
  ∑ s ∈ Finset.range t,
    (∏ r ∈ Finset.range s, apexCoverage (colorCount r + 1) (w r)) *
      guardSum (colorCount s + 1) (w s)

end P06IteratedMycielskiGuard
end


