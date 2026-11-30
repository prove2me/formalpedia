-- Prove2me | solution 1 for Gleason.ProjectionPackage.frame_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:04:47.054819+00:00
-- url     : https://prove2.me/submissions/4e7ec700-3c86-4eb2-8f2d-7c48393c34dc

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_6b.hex_92.Thm_Gleason_isStarProjection_rankOne
public import Theorems.hex_85.hex_cf.Thm_Gleason_ProjectionPackage_p_le_one

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) : OP.frame v ≤ 1 :=
  OP.p_le_one (isStarProjection_rankOne hv)
end Gleason.ProjectionPackage
