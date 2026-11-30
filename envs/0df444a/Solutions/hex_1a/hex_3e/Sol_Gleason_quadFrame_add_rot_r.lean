-- Prove2me | solution 1 for Gleason.quadFrame_add_rot_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:17:21.293939+00:00
-- url     : https://prove2.me/submissions/2af9556e-7dc9-4ef0-9f38-fc6ee6206215

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_84.hex_f8.Thm_Gleason_Frame_sum_sq
public import Theorems.hex_e3.hex_8b.Thm_Gleason_Frame_inner_p_rot_r
public import Theorems.hex_43.hex_fa.Thm_Gleason_Frame_inner_q_rot_r
public import Theorems.hex_2e.hex_3b.Thm_Gleason_Frame_inner_r_rot_r
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) :
    quadFrame M α m p q r s + quadFrame M α m p q r (rot r s)
      = (M + α) - ((M + α) - 2 * m) * latitude r s := by
  have h := F.sum_sq s
  rw [hs, one_pow] at h
  simp only [quadFrame, latitude, F.inner_p_rot_r, F.inner_q_rot_r, F.inner_r_rot_r, neg_sq]
  linear_combination (M + α) * h
end Gleason
