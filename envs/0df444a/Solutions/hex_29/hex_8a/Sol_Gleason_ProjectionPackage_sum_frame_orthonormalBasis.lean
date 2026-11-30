-- Prove2me | solution 1 for Gleason.ProjectionPackage.sum_frame_orthonormalBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:10:20.419431+00:00
-- url     : https://prove2.me/submissions/519c155d-0aea-4868-835a-2ace7dd1cc7c

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_b4.hex_65.Thm_Gleason_sum_rankOne_orthonormalBasis
public import Theorems.hex_df.hex_27.Thm_Gleason_ProjectionPackage_p_sum_rankOne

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
theorem _root_.solution (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    ∑ i, OP.frame (b i) = 1 := by
  rw [← OP.p_sum_rankOne b.orthonormal, sum_rankOne_orthonormalBasis, OP.total_one]
end Gleason.ProjectionPackage
