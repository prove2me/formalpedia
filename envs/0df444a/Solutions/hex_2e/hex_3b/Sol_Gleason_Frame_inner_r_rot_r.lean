-- Prove2me | solution 1 for Gleason.Frame.inner_r_rot_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:02:42.269815+00:00
-- url     : https://prove2.me/submissions/a3c7146c-9b22-4e66-9c90-5ebdfcb104ea

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_0b.hex_6e.Thm_Gleason_Frame_hrr
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left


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
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) : ⟪r, rot r s⟫_ℝ = ⟪r, s⟫_ℝ := by
  rw [rot, inner_add_right, real_inner_smul_right, F.hrr, inner_cross_left]; ring
end Gleason.Frame
