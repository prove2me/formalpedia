-- Prove2me | solution 1 for Gleason.Frame.inner_q_rot_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:44.324255+00:00
-- url     : https://prove2.me/submissions/20c9e3dc-24b8-4360-b7b7-40a48297caea

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_cc.hex_7c.Thm_Gleason_inner_cross_perm
public import Theorems.hex_d3.hex_17.Thm_Gleason_Frame_hqp
public import Theorems.hex_fe.hex_7c.Thm_Gleason_Frame_cross_q_p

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
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) : ⟪q, rot p s⟫_ℝ = -⟪r, s⟫_ℝ := by
  rw [rot, inner_add_right, real_inner_smul_right, F.hqp, inner_cross_perm, F.cross_q_p,
    inner_neg_right, real_inner_comm r s]; ring
end Gleason.Frame
