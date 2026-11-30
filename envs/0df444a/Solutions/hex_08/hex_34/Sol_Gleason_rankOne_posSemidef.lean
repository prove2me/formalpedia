-- Prove2me | solution 1 for Gleason.rankOne_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:46:36.545919+00:00
-- url     : https://prove2.me/submissions/82a0efee-124d-4215-bb24-d1d675700904

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) : (rankOne v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (R := ℂ) (⇑v)
end Gleason
