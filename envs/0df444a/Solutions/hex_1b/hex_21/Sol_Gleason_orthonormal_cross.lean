-- Prove2me | solution 1 for Gleason.orthonormal_cross
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:35:58.876892+00:00
-- url     : https://prove2.me/submissions/5b11014c-80ff-4038-adc6-702cc8fba592

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right
public import Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) : Orthonormal ℝ ![x, y, cross x y] :=
  orthonormal_triple_iff.mpr ⟨hx, hy, norm_cross_of_orthonormal hx hy hxy, hxy,
    inner_cross_left x y, inner_cross_right x y⟩
end Gleason
