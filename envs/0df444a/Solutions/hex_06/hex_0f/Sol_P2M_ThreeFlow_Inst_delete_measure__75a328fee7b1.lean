-- Prove2me | solution 1 for P2M_ThreeFlow_Inst_delete_measure__75a328fee7b1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:34:26.209592+00:00
-- url     : https://prove2.me/submissions/efc5b7ee-499b-4603-99bf-68ac7908a3fc

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_55.hex_3b.Thm_ThreeFlow_Inst_delete_d
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.forty_z


attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution {e : E} (he : e ∈ I.M.act) (s : ZMod 3) :
    (I.delete e s).measure < I.measure := by
  have h1 : (I.delete e s).M.act.card + 1 = I.M.act.card := card_erase_add_one he
  have h2 := delete_d I e s {I.z}
  have h3 : chi I.M {I.z} e ≤ 1 := by unfold chi; split_ifs <;> omega
  have h4 : (I.delete e s).S = I.S := rfl
  simp only [measure, h4]
  omega
end ThreeFlow.Inst
