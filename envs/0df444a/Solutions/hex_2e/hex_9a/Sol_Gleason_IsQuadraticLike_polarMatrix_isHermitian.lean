-- Prove2me | solution 1 for Gleason.IsQuadraticLike.polarMatrix_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:35:21.022481+00:00
-- url     : https://prove2.me/submissions/999299ce-7ba6-4756-b3ea-bb15e3e4a5cd

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_6f.hex_e1.Thm_Gleason_IsQuadraticLike_sesq_conj_symm

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq
namespace Gleason.IsQuadraticLike
theorem _root_.solution : (polarMatrix q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, polarMatrix, Matrix.of_apply, Complex.star_def]
  exact (hq.sesq_conj_symm (EuclideanSpace.single k (1:ℂ))
    (EuclideanSpace.single j (1:ℂ))).symm
end Gleason.IsQuadraticLike
