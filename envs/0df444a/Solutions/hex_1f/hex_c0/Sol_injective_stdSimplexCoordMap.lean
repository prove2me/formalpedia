-- Prove2me | solution 1 for injective_stdSimplexCoordMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:47.587415+00:00
-- url     : https://prove2.me/submissions/b72f78d0-eb4f-4fb6-a442-53946d84629e

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity
variable [CommRing R]
theorem _root_.solution (i : ι) :
    Function.Injective (stdSimplexCoordMap (R := R) i) := by
  intro x y hxy
  have h := congrArg (stdSimplexCoordProj i) hxy
  simpa using h
