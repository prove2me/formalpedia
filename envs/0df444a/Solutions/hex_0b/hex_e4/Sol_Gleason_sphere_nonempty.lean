-- Prove2me | solution 1 for Gleason.sphere_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:19:17.711439+00:00
-- url     : https://prove2.me/submissions/3fe405de-386b-4383-a5ab-12e594cf1d2a

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
theorem _root_.solution : (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
  ⟨f (EuclideanSpace.single 0 1), EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; exact norm_one, rfl⟩
end Gleason
