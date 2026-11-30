-- Prove2me | solution 1 for Gleason.ProjectionPackage.norm_sq_smul_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:00:04.53678+00:00
-- url     : https://prove2.me/submissions/01db3334-dbe7-4406-8a6e-0d9b03229e10

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_a4.hex_22.Thm_Gleason_orthonormal_pair_iff
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo
attribute [local simp] Gleason.ProjectionPackage.ext_zero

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
theorem _root_.solution {x y : EuclideanSpace ℂ (Fin N)} (hxy : Orthonormal ℂ ![x, y])
    (a b : ℂ) : ‖a • x + b • y‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨hx, hy, hxy'⟩ := orthonormal_pair_iff.mp hxy
  have hyx : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxy', map_zero]
  have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have hyy : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (a • x + b • y)
  rw [← h]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hxx, hyy, hxy',
    hyx, mul_zero, zero_add, add_zero, mul_one, Complex.sq_norm]
  simp [Complex.normSq_apply]
end Gleason.ProjectionPackage
