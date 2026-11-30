-- Prove2me | solution 1 for Gleason.rankOne_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:51:07.353624+00:00
-- url     : https://prove2.me/submissions/e4c61c57-8ed0-46d1-9b5f-79e077649b21

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_08.hex_34.Thm_Gleason_rankOne_posSemidef

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) : (rankOne v).IsHermitian :=
  (rankOne_posSemidef v).isHermitian
end Gleason
