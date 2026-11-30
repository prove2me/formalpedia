-- Prove2me | solution 1 for Gleason.norm_rotInv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:34.834296+00:00
-- url     : https://prove2.me/submissions/142e955e-a00c-4c3e-98c5-779a082275aa

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_68.hex_83.Thm_Gleason_Frame_hpp
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_ff.hex_21.Thm_Gleason_inner_cross_cross
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {p n : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hn : ‖n‖ = 1) :
    ‖rotInv p n‖ = 1 := by
  refine norm_eq_one_of_real_inner_self ?_
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hc : ⟪p, cross p n⟫_ℝ = 0 := inner_cross_left p n
  have hc' : ⟪cross p n, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact hc
  simp only [rotInv, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hpp, hc, hc', inner_cross_cross, hnn]
  rw [real_inner_comm n p]
  ring
end Gleason
