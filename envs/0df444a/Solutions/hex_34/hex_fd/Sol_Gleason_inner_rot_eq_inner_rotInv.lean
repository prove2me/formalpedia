-- Prove2me | solution 1 for Gleason.inner_rot_eq_inner_rotInv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:34.038788+00:00
-- url     : https://prove2.me/submissions/a2a04215-5002-4f6d-9d5a-896fd5f64a4d

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_cc.hex_7c.Thm_Gleason_inner_cross_perm
public import Theorems.hex_03.hex_7b.Thm_Gleason_cross_eq_neg_cross

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (p n s : EuclideanSpace ℝ (Fin 3)) :
    ⟪n, rot p s⟫_ℝ = ⟪rotInv p n, s⟫_ℝ := by
  rw [rot, rotInv, inner_add_right, real_inner_smul_right, inner_sub_left,
    real_inner_smul_left, inner_cross_perm n p s, cross_eq_neg_cross n p, inner_neg_right,
    real_inner_comm n p, real_inner_comm (cross p n) s]
  ring
end Gleason
