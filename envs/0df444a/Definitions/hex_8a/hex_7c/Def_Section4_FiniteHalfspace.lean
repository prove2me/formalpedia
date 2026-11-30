-- Prove2me | Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
-- name    : Section4_FiniteHalfspace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:45:18.678344+00:00
-- url     : https://prove2.me/theorems/8a7c97e5-6cee-484e-b90e-ab4ca8d92c59
-- title:
--   Finite Halfspace
-- statement:
--   Definitions and structural lemmas for Finite Halfspace, from Paul Jenkins (jenkins-byu/nonnegativity-cutoffs-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nonnegativity cutoffs for level-one real modular forms development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
set_option autoImplicit false
open Filter Metric Set
open scoped Topology
namespace Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def halfspace (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) (n : ℕ) : Set V :=
  {v | 0 ≤ e n + b n v}
def finiteIntersection (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) (I : Finset ℕ) : Set V :=
  {v | ∀ n ∈ I, v ∈ halfspace e b n}
def fullIntersection (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) : Set V :=
  {v | ∀ n, v ∈ halfspace e b n}
def EventuallyContainsClosedBalls (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, closedBall (0 : V) R ⊆ halfspace e b n
end Section4.FiniteHalfspace


