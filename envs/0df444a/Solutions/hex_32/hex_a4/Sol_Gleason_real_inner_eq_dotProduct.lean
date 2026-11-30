-- Prove2me | solution 1 for Gleason.real_inner_eq_dotProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:09:22.185+00:00
-- url     : https://prove2.me/submissions/d46c5824-a11e-4fd6-b514-aa78a7f99c19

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
namespace Gleason
theorem _root_.solution (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, y⟫_ℝ = ⇑x ⬝ᵥ ⇑y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
end Gleason
