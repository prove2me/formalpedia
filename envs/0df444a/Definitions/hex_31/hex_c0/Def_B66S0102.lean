-- Prove2me | Definitions.hex_31.hex_c0.Def_B66S0102
-- name    : B66S0102
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:43:13.731562+00:00
-- url     : https://prove2.me/theorems/31c0ac6f-97e9-5036-a865-a390bf93652a
-- title:
--   Bernoulli tilt budgets and weighted roots
-- statement:
--   Defines the odds-coordinate tilt budget, finite mixture and terminal budget, probability normalization, and bounds on analytic root multiplicities.
-- source:
--   Formalized research result, inventory entry S01-02.

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators
open Set Filter Topology
noncomputable section

namespace TiltComparison

/-- A positive shift is the prior's odds of failure. The tilt variable is `x = exp λ`. -/
def curve (a x : ℝ) : ℝ := x/(x+a)*Real.log x-Real.log ((x+a)/(1+a))

def mixture (s : Finset ℝ) (c : ℝ→ℝ) (x : ℝ) : ℝ := ∑ a∈s,c a*curve a x

def terminalBudget (s : Finset ℝ) (c : ℝ→ℝ) : ℝ := ∑ a∈s,c a*Real.log (1+a)

/-- A certified lower count of the analytic multiplicities of a finite set above `l`. -/
def rootWeights (f : ℝ→ℝ) (l : ℝ) (S : Finset ℝ) (k : ℝ→ℕ) : Prop :=
  ∀ x∈S,l<x ∧ 0<k x ∧ ((k x : ℕ) : ℕ∞)≤analyticOrderAt f x

def rootBound (f : ℝ→ℝ) (l : ℝ) (n : ℕ) : Prop :=
  ∀ S : Finset ℝ,∀ k : ℝ→ℕ,rootWeights f l S k → (∑ x∈S,k x)≤n

def probabilities (s : Finset ℝ) (c : ℝ→ℝ) : Prop := (∀ a∈s,0≤c a) ∧ ∑ a∈s,c a=1

end TiltComparison


