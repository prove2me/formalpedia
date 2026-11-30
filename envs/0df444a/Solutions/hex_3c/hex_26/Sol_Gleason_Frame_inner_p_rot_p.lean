-- Prove2me | solution 1 for Gleason.Frame.inner_p_rot_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:58:45.901127+00:00
-- url     : https://prove2.me/submissions/f726b3b0-f6af-4944-9722-a2b5b80b3ddd

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_68.hex_83.Thm_Gleason_Frame_hpp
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
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) : ⟪p, rot p s⟫_ℝ = ⟪p, s⟫_ℝ := by
  rw [rot, inner_add_right, real_inner_smul_right, F.hpp, inner_cross_left]; ring
end Gleason.Frame
