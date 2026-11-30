-- Prove2me | solution 1 for isClosedEmbedding_stdSimplexCoordMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:04.831984+00:00
-- url     : https://prove2.me/submissions/0db9c5f8-e19c-4e9d-9386-e11b5d14b983

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Theorems.hex_e9.hex_d9.Thm_isClosed_stdSimplexAffineSet

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity
theorem _root_.solution (i : ι) :
    Topology.IsClosedEmbedding (stdSimplexCoordMap (R := ℝ) i) :=
  (isClosed_stdSimplexAffineSet (ι := ι)).isClosedEmbedding_subtypeVal.comp
    (stdSimplexCoordHomeomorph i).isClosedEmbedding
