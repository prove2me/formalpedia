-- Prove2me | solution 1 for Gleason.ProjectionPackage.ext_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:51:36.30535+00:00
-- url     : https://prove2.me/submissions/c68b4fd9-3546-42e8-8622-7a411b81f015

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_c2.hex_73.Thm_Gleason_ProjectionPackage_frame_smul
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
theorem _root_.solution (c : ℂ) (v : EuclideanSpace ℂ (Fin N)) : OP.ext (c • v) = ‖c‖ ^ 2 * OP.ext v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hphase : ‖c / (‖c‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hcn.ne']
  have hvec : ((‖c • v‖⁻¹ : ℝ) : ℂ) • (c • v) = (c / (‖c‖ : ℂ)) • (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by
    rw [smul_smul, smul_smul, norm_smul, mul_inv]
    congr 1
    push_cast
    field_simp
  rw [ext, ext, hvec, OP.frame_smul hphase, norm_smul, mul_pow]
  ring
end Gleason.ProjectionPackage
