-- Prove2me | solution 1 for Gleason.inner_cross_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:19:59.159833+00:00
-- url     : https://prove2.me/submissions/26de8f4e-0037-4568-8005-5d5116577e88

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_32.hex_a4.Thm_Gleason_real_inner_eq_dotProduct

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (x y : EuclideanSpace ℝ (Fin 3)) : ⟪y, cross x y⟫_ℝ = 0 := by
  rw [real_inner_eq_dotProduct, coe_cross, dot_cross_self]
end Gleason
