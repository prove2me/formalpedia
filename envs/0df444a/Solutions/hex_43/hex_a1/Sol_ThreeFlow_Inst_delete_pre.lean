-- Prove2me | solution 1 for ThreeFlow.Inst.delete_pre
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:33:56.197698+00:00
-- url     : https://prove2.me/submissions/3a67af1d-8e0b-444c-ad55-fb5d94809aab

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_f2.hex_8d.Thm_ThreeFlow_Inst_kappa_root_eq
public import Theorems.hex_cf.hex_4f.Thm_ThreeFlow_bd_delE
public import Theorems.hex_17.hex_79.Thm_ThreeFlow_cut_delE_subset
public import Theorems.hex_7f.hex_47.Thm_ThreeFlow_kappa_eq_zero_of_not_mem
public import Theorems.hex_8d.hex_f4.Thm_ThreeFlow_sum_univ_kappa
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.forty_z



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
theorem _root_.solution (hI : I.Pre) {e : E} {s : ZMod 3} (hsD : e ∈ I.M.cut {I.z} → s = I.D e) :
    (I.delete e s).Pre := by
  refine ⟨hI.z_mem, fun e' he' => hI.ends e' (mem_of_mem_erase he'), fun v hv => ?_, ?_,
    fun e' he' => hI.D_ne e' (cut_delE_subset _ _ _ he'), ?_⟩
  · change I.β v - kappa I.M (fun _ => s) v e = 0
    rw [hI.β_out v hv, kappa_eq_zero_of_not_mem hI.ends hv, sub_zero]
  · simp only [delete, sum_sub_distrib, hI.sum_β, sum_univ_kappa, sub_zero]
  · have h := bd_delE I.M e I.D I.z
    simp only [delete]
    rw [← kappa_root_eq hsD, ← hI.D_bd, ← h]
    ring
end ThreeFlow.Inst
