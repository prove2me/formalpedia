-- Prove2me | solution 1 for continuous_stdSimplexAggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:46.531355+00:00
-- url     : https://prove2.me/submissions/9c90d8b3-9c0b-402d-8315-88026b6c69ac

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity
theorem _root_.solution {κ R : Type*} [Finite κ] [Semiring R]
    [TopologicalSpace R] [ContinuousAdd R] (f : ι → κ) :
    Continuous (stdSimplexAggregate (R := R) f) :=
  FunOnFinite.continuous_linearMap R R f
