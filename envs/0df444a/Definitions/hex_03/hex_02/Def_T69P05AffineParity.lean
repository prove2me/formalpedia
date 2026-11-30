-- Prove2me | Definitions.hex_03.hex_02.Def_T69P05AffineParity
-- name    : T69P05AffineParity
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:32:30.857365+00:00
-- url     : https://prove2.me/theorems/0302567d-0f62-594f-96a5-89a2ee25ee0b
-- title:
--   Finite affine-dependency parity-bias model
-- statement:
--   Defines points in F₂^ℓ, affine dependencies and their supports, injective point configurations, full affine span, probability weights, nonzero linear tests, parity bias, and the finite maximum over nonzero tests. The open theorem states both the lower bound for every probability weighting and attainment by the specified weighting.
-- source:
--   P05:055, historical research record P05.jsonl line 54

import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section

namespace AffineDependencyParity

abbrev Point (ell : ℕ) := Fin ell → ZMod 2
abbrev Weights (M : ℕ) := Fin M → ℝ

def IsAffineDependency {ell M : ℕ} (x : Fin M → Point ell) (c : Fin M → ZMod 2) : Prop :=
  (∑ i, c i = 0) ∧ (∀ j, ∑ i, c i * x i j = 0)

def IsNonzero {M : ℕ} (c : Fin M → ZMod 2) : Prop := ∃ i, c i ≠ 0

def DependencyVector {M : ℕ} (D : Finset (Fin M)) : Fin M → ZMod 2 :=
  fun i => if i ∈ D then 1 else 0

def ProbabilityWeights {M : ℕ} (p : Weights M) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def ParityBias {ell M : ℕ} (x : Fin M → Point ell) (p : Weights M) (a : Point ell) : ℝ :=
  |∑ i, p i * (if (∑ j, a j * x i j) = (1 : ZMod 2) then (-1 : ℝ) else (1 : ℝ))|

def NonzeroTest (ell : ℕ) (a : Point ell) : Prop := ∃ j, a j ≠ 0

def MaxParityBias {ell M : ℕ} (x : Fin M → Point ell) (p : Weights M) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty
    (fun a : Point ell => if NonzeroTest ell a then ParityBias x p a else -1)
/-- Full affine span, expressed by the absence of a nonzero linear functional
constant on all the points. -/
def AffinelySpans {ell M : ℕ} (x : Fin M → Point ell) : Prop :=
  ∀ a : Point ell, NonzeroTest ell a →
    ∃ i j : Fin M, (∑ k, a k * (x i k - x j k)) ≠ 0

end AffineDependencyParity


