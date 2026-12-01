-- Prove2me | solution 1 for ThreeFlow.PairData.mem_cut_lift_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:32:18.593332+00:00
-- url     : https://prove2.me/submissions/a5b793eb-85d5-4378-9431-f8a6a9315cb0

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_d9.hex_5a.Thm_ThreeFlow_agreeOff_mem_cut
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_37.hex_36.Thm_ThreeFlow_Ends_crosses_iff
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_f4.hex_4e.Thm_ThreeFlow_PairData_ends_lift
public import Theorems.hex_f6.hex_c3.Thm_ThreeFlow_agreeOff_liftPair
public import Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b x y : V} {p q e : E}
namespace ThreeFlow
namespace PairData
theorem _root_.solution (h : PairData M u p q a b) {A : Finset V} (huA : u ∉ A)
    (hbA : b ∉ A) : e ∈ (liftPair M u p q b).cut A ↔ e ∈ M.cut A ∧ e ≠ q := by
  by_cases heq : e = q
  · subst heq
    simp [MG.mem_cut, liftPair]
  by_cases hep : e = p
  · subst hep
    rw [mem_cut_iff_crosses, mem_cut_iff_crosses, h.ends_lift.crosses_iff, h.hp.crosses_iff]
    simp only [huA, hbA, false_and, true_and, false_or, not_false_eq_true, and_true, heq]
    tauto
  · have := agreeOff_mem_cut (agreeOff_liftPair M u p q b) A (e := e) (by simp [heq, hep])
    rw [← this]
    simp [heq]
end PairData
end ThreeFlow
