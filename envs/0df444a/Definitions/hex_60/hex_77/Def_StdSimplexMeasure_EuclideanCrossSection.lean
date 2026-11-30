-- Prove2me | Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
-- name    : StdSimplexMeasure_EuclideanCrossSection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:37:14.999535+00:00
-- url     : https://prove2.me/theorems/607766c4-3518-4f59-afa1-f376756dced5
-- title:
--   Euclidean Cross Section
-- statement:
--   Definitions and structural lemmas for Euclidean Cross Section, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/EuclideanCrossSection.lean

module
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Volume.Measure
set_option autoImplicit true
@[expose] public section
open MeasureTheory Measure Module Submodule AffineSubspace
open scoped ENNReal NNReal
public section
@[expose] section
noncomputable section
namespace EuclideanGeometry
variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V]
variable [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P]
end EuclideanGeometry


