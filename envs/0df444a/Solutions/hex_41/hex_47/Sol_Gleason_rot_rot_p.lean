-- Prove2me | solution 1 for Gleason.rot_rot_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:15:08.773153+00:00
-- url     : https://prove2.me/submissions/f889e3f9-90dc-436f-b1d7-b1c369223c8d

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_82.hex_6f.Thm_Gleason_Frame_hrp
public import Theorems.hex_d3.hex_17.Thm_Gleason_Frame_hqp
public import Theorems.hex_68.hex_83.Thm_Gleason_Frame_hpp
public import Theorems.hex_d4.hex_4a.Thm_Gleason_Frame_eq_of_inner
public import Theorems.hex_3c.hex_26.Thm_Gleason_Frame_inner_p_rot_p
public import Theorems.hex_04.hex_85.Thm_Gleason_Frame_inner_q_rot_p
public import Theorems.hex_85.hex_6c.Thm_Gleason_Frame_inner_r_rot_p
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
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  (heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s)
  (hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s)
  (hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s)
include F heven hrotp hrotr
omit heven hrotp hrotr
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) :
    rot p (rot p s) = (2 * ⟪p, s⟫_ℝ) • p - s := by
  refine F.eq_of_inner ?_ ?_ ?_ <;>
    simp only [inner_sub_right, real_inner_smul_right, F.hpp, F.hqp, F.hrp, F.inner_p_rot_p,
      F.inner_q_rot_p, F.inner_r_rot_p] <;> ring
end Gleason
