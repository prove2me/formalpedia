-- Prove2me | solution 1 for ThreeFlow.Inst.cut_compl_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:51.898157+00:00
-- url     : https://prove2.me/submissions/1f8ae309-486d-4ad0-a89e-3f132f3c028a

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_ee.hex_fa.Thm_ThreeFlow_Inst_subset_S_of
public import Theorems.hex_be.hex_05.Thm_ThreeFlow_cut_compl_eq


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}
namespace ThreeFlow.Inst
theorem _root_.solution (hI : I.Pre) (hAW : A ⊆ I.W) : I.M.cut (I.S \ A) = I.M.cut A := by
  rw [cut_compl_eq hI.ends A, inter_eq_left.mpr (subset_S_of hAW)]
end ThreeFlow.Inst
