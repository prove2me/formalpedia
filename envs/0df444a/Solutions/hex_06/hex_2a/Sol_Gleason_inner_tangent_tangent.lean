-- Prove2me | solution 1 for Gleason.inner_tangent_tangent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:49:12.782797+00:00
-- url     : https://prove2.me/submissions/629e241f-7cdf-49c4-b6e1-fdada295c972

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
namespace Gleason
theorem _root_.solution (z w : ℂ) :
    ⟪tangent e₁ e₂ z, tangent e₁ e₂ w⟫_ℝ = (z * conj w).re := by
  obtain ⟨-, h1, h2, -, -, h12⟩ := orthonormal_triple_iff.mp he
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  simp only [tangent, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h11,
    h22, h12, h21, RCLike.conj_to_real, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring
end Gleason
