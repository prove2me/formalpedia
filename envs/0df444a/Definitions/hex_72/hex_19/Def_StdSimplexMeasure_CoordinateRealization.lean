-- Prove2me | Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
-- name    : StdSimplexMeasure_CoordinateRealization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:49:26.803374+00:00
-- url     : https://prove2.me/theorems/721930ad-6d02-5db8-92bc-12dc5c4393e2
-- title:
--   Coordinate Realization
-- statement:
--   Definitions and structural lemmas for Coordinate Realization, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section StdSimplexCoordinateRealization
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
section OrderedSemiring
variable [Semiring R] [PartialOrder R]
end OrderedSemiring
section OrderedRing
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]
end OrderedRing
namespace Convexity.StdSimplex
section IntrinsicAggregation
variable {κ : Type*} [Fintype κ]
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
end IntrinsicAggregation
end Convexity.StdSimplex
section RealTopology
namespace Convexity.StdSimplex
def homeomorphFreeCoords (i : ι) :
    stdSimplexFreeCoords (R := ℝ) i ≃ₜ StdSimplex ℝ ι where
  toEquiv := equivFreeCoords i
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact (continuous_stdSimplexCoordMap i).comp continuous_subtype_val
  continuous_invFun :=
    ((continuous_stdSimplexCoordProj i).comp continuous_coordinates).subtype_mk _
end Convexity.StdSimplex
end RealTopology
end StdSimplexCoordinateRealization


