-- Prove2me | solution 1 for ThreeFlow.PairData.chi_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:24:30.957363+00:00
-- url     : https://prove2.me/submissions/d0ed1153-e8a6-4063-bfcb-27735ea4cfb2

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_a6.hex_64.Thm_ThreeFlow_Ends_chi_eq
public import Theorems.hex_f4.hex_4e.Thm_ThreeFlow_PairData_ends_lift
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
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
variable {M : MG V E} {u a b : V} {p q : E}
namespace ThreeFlow
namespace PairData
theorem _root_.solution (h : PairData M u p q a b) (A : Finset V) :
    chi (liftPair M u p q b) A p + chi (liftPair M u p q b) A q =
      if (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) then 1 else 0 := by
  rw [h.ends_lift.chi_eq]
  have : chi (liftPair M u p q b) A q = 0 := by simp [chi, Crosses, liftPair]
  rw [this, add_zero]
end PairData
end ThreeFlow
