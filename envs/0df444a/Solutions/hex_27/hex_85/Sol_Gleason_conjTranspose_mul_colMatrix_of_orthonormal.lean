-- Prove2me | solution 1 for Gleason.conjTranspose_mul_colMatrix_of_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:23:30.995345+00:00
-- url     : https://prove2.me/submissions/e7efcebc-1b11-4007-baf1-fa51293559f0

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_e4.hex_a2.Thm_Gleason_conjTranspose_mul_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}
namespace Gleason
theorem _root_.solution {e : Fin k → EuclideanSpace 𝕜 (Fin N)}
    (he : Orthonormal 𝕜 e) : (colMatrix e)ᴴ * colMatrix e = 1 := by
  ext i j
  rw [conjTranspose_mul_colMatrix_apply, orthonormal_iff_ite.mp he, Matrix.one_apply]
end Gleason
