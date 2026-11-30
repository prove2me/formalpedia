-- Prove2me | solution 1 for Convexity.StdSimplex.isClosedEmbedding_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:39.320253+00:00
-- url     : https://prove2.me/submissions/e95db75f-e898-4874-8608-4e8359137d57

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Theorems.hex_a3.hex_5e.Thm_Convexity_StdSimplex_range_coordinates

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Classical
open Convexity Convexity.StdSimplex
variable {R : Type*} [Semiring R] [PartialOrder R]
variable {ι : Type*} [Fintype ι]
namespace Convexity.StdSimplex
theorem _root_.solution [TopologicalSpace R] [OrderClosedTopology R]
    [ContinuousAdd R] : Topology.IsClosedEmbedding (coordinates (R := R) (ι := ι)) where
  toIsEmbedding := isEmbedding_coordinates
  isClosed_range := by rw [range_coordinates]; exact isClosed_coordinateSet R ι
end Convexity.StdSimplex
