-- Prove2me | solution 1 for Gleason.rankOne_mul_rankOne_of_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:33:31.363448+00:00
-- url     : https://prove2.me/submissions/00f97239-8928-4f45-9c05-6de6da7d9247

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_06.Thm_Gleason_rankOne_mul_rankOne_of_inner_eq_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {i j : Fin k} (hij : i ≠ j) : rankOne (e i) * rankOne (e j) = 0 :=
  rankOne_mul_rankOne_of_inner_eq_zero (he.inner_eq_zero hij)
end Gleason
