-- Prove2me | solution 1 for ThreeFlow.Inst.EdgeUV.kappa_other
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:19.891676+00:00
-- url     : https://prove2.me/submissions/1924d18c-c6ab-47ac-9bbf-9957efdd7ebc

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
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
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}
namespace ThreeFlow.Inst
namespace EdgeUV
theorem _root_.solution (h : EdgeUV I e u v) (g : E → ZMod 3) {x : V} (hxu : x ≠ u)
    (hxz : x ≠ I.z) : kappa (moveEnd I.M e u I.z) g x e = kappa I.M g x e := by
  have := h.ne
  have := h.hu
  have := h.hv
  rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [kappa, moveEnd, h.act, h1, h2, h.ne, h.ne.symm, h.hu, h.hv, Ne.symm hxu,
      Ne.symm hxz, hxu, hxz]
end EdgeUV
end ThreeFlow.Inst
