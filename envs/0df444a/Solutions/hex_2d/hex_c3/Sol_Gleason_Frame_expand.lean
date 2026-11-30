-- Prove2me | solution 1 for Gleason.Frame.expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:30.191214+00:00
-- url     : https://prove2.me/submissions/e6baaa47-d544-4f32-9014-0ad391de1677

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_33.hex_6d.Thm_Gleason_Frame_orthonormal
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
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F
namespace Gleason.Frame
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) :
    s = ⟪p, s⟫_ℝ • p + ⟪q, s⟫_ℝ • q + ⟪r, s⟫_ℝ • r := by
  have h := (orthonormalBasisOfTriple F.orthonormal).sum_repr' s
  simp only [coe_orthonormalBasisOfTriple, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  exact h.symm
end Gleason.Frame
