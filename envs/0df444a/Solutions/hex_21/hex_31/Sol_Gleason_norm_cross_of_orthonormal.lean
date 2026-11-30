-- Prove2me | solution 1 for Gleason.norm_cross_of_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:28:40.649835+00:00
-- url     : https://prove2.me/submissions/8aca29fd-08a5-41fc-a7f7-900ce89ae8aa

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_ff.hex_21.Thm_Gleason_inner_cross_cross

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) : ‖cross x y‖ = 1 := by
  have h : ⟪cross x y, cross x y⟫_ℝ = 1 := by
    rw [inner_cross_cross, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy, hxy,
      real_inner_comm, hxy]
    norm_num
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (cross x y)]
end Gleason
