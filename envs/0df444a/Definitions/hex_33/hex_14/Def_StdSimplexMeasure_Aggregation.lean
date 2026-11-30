-- Prove2me | Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
-- name    : StdSimplexMeasure_Aggregation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:51:37.521317+00:00
-- url     : https://prove2.me/theorems/33145db0-1819-4963-ba12-c2e5bf11c959
-- title:
--   Aggregation
-- statement:
--   Definitions and structural lemmas for Aggregation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section StdSimplexAggregation
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity
abbrev stdSimplexAggregate {κ R : Type*} [Finite κ] [Semiring R]
    (f : ι → κ) : (ι → R) → (κ → R) :=
  FunOnFinite.linearMap R R f
namespace Convexity.StdSimplex
variable {κ R : Type*} [Fintype κ]
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
end Convexity.StdSimplex
def stdSimplexAggregateFiberCard {κ : Type*} (f : ι → κ) (k : κ) : ℕ := by
  classical
  exact Fintype.card {i : ι // f i = k}
end StdSimplexAggregation


