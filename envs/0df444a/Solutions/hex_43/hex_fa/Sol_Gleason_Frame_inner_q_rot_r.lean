-- Prove2me | solution 1 for Gleason.Frame.inner_q_rot_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:45.19211+00:00
-- url     : https://prove2.me/submissions/75c39e9f-c9e1-47f8-a7a5-364b6bec8f39

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_cc.hex_7c.Thm_Gleason_inner_cross_perm
public import Theorems.hex_42.hex_ea.Thm_Gleason_Frame_cross_q_r

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F
namespace Gleason.Frame
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) : ⟪q, rot r s⟫_ℝ = ⟪p, s⟫_ℝ := by
  rw [rot, inner_add_right, real_inner_smul_right, F.hqr, inner_cross_perm, F.cross_q_r,
    real_inner_comm p s]; ring
end Gleason.Frame
