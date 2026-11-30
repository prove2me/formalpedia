-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:37:34.98605+00:00
-- url     : https://prove2.me/submissions/5931b282-a3f3-4ac4-aedf-999ff2956735

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_c0.hex_1f.Thm_Gleason_IsQuadraticLike_sesq_add_right
public import Theorems.hex_8a.hex_23.Thm_Gleason_IsQuadraticLike_sesq_smul_real_right
public import Theorems.hex_64.hex_64.Thm_Gleason_IsQuadraticLike_sesq_smul_I_right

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
theorem _root_.solution (c : ℂ) (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q u (c • v) = c * sesq q u v := by
  have hdecomp : c • v = ((c.re : ℝ) : ℂ) • v + ((c.im : ℝ) : ℂ) • (Complex.I • v) := by
    rw [smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im c).symm
  rw [hdecomp, hq.sesq_add_right, hq.sesq_smul_real_right, hq.sesq_smul_real_right,
    sesq_smul_I_right]
  have hc : ((c.re : ℝ) : ℂ) + ((c.im : ℝ) : ℂ) * Complex.I = c := Complex.re_add_im c
  linear_combination sesq q u v * hc
end Gleason.IsQuadraticLike
