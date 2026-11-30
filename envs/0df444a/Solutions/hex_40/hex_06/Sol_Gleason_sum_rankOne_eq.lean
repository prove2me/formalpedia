-- Prove2me | solution 1 for Gleason.sum_rankOne_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:42:02.859809+00:00
-- url     : https://prove2.me/submissions/3a91acad-a286-4628-b9ac-476167b2ffae

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_c4.hex_f8.Thm_Gleason_sum_vecMulVec_eq_colMatrix_mul

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (e : Fin N → EuclideanSpace ℂ (Fin N)) :
    ∑ i, rankOne (e i) = colMatrix e * (colMatrix e)ᴴ :=
  sum_vecMulVec_eq_colMatrix_mul e
end Gleason
