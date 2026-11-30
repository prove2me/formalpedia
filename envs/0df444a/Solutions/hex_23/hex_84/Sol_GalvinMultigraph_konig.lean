-- Prove2me | solution 1 for GalvinMultigraph.konig
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:28:10.310995+00:00
-- url     : https://prove2.me/submissions/88f90382-51f7-4c47-b86a-3f19223633b5

module
public import Definitions.hex_7a.hex_6c.Def_GalvinMultigraph_Gadget
public import Definitions.hex_b0.hex_a0.Def_GalvinLib_Galvin
public import Definitions.hex_f5.hex_f0.Def_GalvinMultigraph_Main
public import Theorems.hex_e3.hex_e5.Thm_GalvinMultigraph_galvin
public import Theorems.hex_b0.hex_89.Thm_GalvinMultigraph_Gadget_lists_aEdge
public import Theorems.hex_b6.hex_33.Thm_GalvinMultigraph_Gadget_lists_bEdge
public import Theorems.hex_de.hex_07.Thm_GalvinMultigraph_Gadget_lists_innerEdge
public import Theorems.hex_0e.hex_80.Thm_GalvinMultigraph_Gadget_lists_rowEdge
public import Theorems.hex_a2.hex_d8.Thm_Galvin_galvin
public import Theorems.hex_2d.hex_a1.Thm_LeanPool_Vizing_PEC_kempeSwap_col
public import Theorems.hex_3b.hex_44.Thm_LeanPool_Vizing_PEC_setEdge_col
public import Theorems.hex_15.hex_2d.Thm_LeanPool_Vizing_PEC_updFun_left
public import Theorems.hex_d7.hex_a2.Thm_LeanPool_Vizing_PEC_updFun_right
attribute [local simp] GalvinMultigraph.Gadget.lists_aEdge
attribute [local simp] GalvinMultigraph.Gadget.lists_bEdge
attribute [local simp] GalvinMultigraph.Gadget.lists_innerEdge
attribute [local simp] GalvinMultigraph.Gadget.lists_rowEdge
attribute [local simp] LeanPool.Vizing.PEC.kempeSwap_col
attribute [local simp] LeanPool.Vizing.PEC.setEdge_col
attribute [local simp] LeanPool.Vizing.PEC.updFun_left
attribute [local simp] LeanPool.Vizing.PEC.updFun_right



set_option autoImplicit true
@[expose] public section
public section
open GalvinMultigraph
open Finset
variable {A B E Color : Type*}
namespace GalvinMultigraph
theorem _root_.solution [Fintype A] [Fintype B] [Finite E] (a : E → A) (b : E → B) :
    ∃ c : E → Fin (maxDegree a b), Proper a b c := by
  obtain ⟨c, _, hc⟩ := galvin a b (fun _ => (univ : Finset (Fin (maxDegree a b))))
    (by intro e; simp)
  exact ⟨c, hc⟩
end GalvinMultigraph
