-- Prove2me | Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
-- name    : StdSimplexMeasure_PositiveSimplex_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:03:54.539525+00:00
-- url     : https://prove2.me/theorems/e49873d2-3b20-401c-9efb-4e2a74f37c83
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
@[expose] public section
noncomputable section
def posSimplexFin (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}
def posSimplexFinSuccSlices (n : ℕ) (r : ℝ) :
    Set (ℝ × (Fin n → ℝ)) :=
  {p | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ p.1 + ∑ i, p.2 i ≤ r}
def posSimplex (α : Type*) [Fintype α] (r : ℝ) : Set (α → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}
def posSimplexSlices {α : Type*} [Fintype α] (i : α) (r : ℝ) :
    Set (ℝ × ({j : α // j ≠ i} → ℝ)) := by
  classical
  exact {p | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧ p.1 + ∑ j, p.2 j ≤ r}


