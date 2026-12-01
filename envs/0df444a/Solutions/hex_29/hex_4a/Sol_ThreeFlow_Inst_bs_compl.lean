-- Prove2me | solution 1 for ThreeFlow.Inst.bs_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:53.191119+00:00
-- url     : https://prove2.me/submissions/71f123c9-703d-44ec-9c07-b348f3797b05

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_ee.hex_fa.Thm_ThreeFlow_Inst_subset_S_of
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.contrRoot_z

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
theorem _root_.solution (hI : I.Pre) (hAW : A ⊆ I.W) : I.bs (I.S \ A) = -I.bs A := by
  have h1 : I.bs (I.S \ A) + I.bs A = 0 := by
    simp only [bs]
    rw [sum_sdiff (subset_S_of hAW), ← hI.sum_β]
    exact sum_subset (subset_univ _) fun v _ hv => hI.β_out v hv
  linear_combination h1
end ThreeFlow.Inst
