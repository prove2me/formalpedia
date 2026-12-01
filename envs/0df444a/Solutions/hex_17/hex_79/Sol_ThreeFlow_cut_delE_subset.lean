-- Prove2me | solution 1 for ThreeFlow.cut_delE_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:09:45.822966+00:00
-- url     : https://prove2.me/submissions/19919ff2-0489-4519-abb3-76bd0f069092

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (e : E) (A : Finset V) : (delE M e).cut A ⊆ M.cut A := by
  intro e' he'
  rw [MG.mem_cut] at he' ⊢
  exact ⟨mem_of_mem_erase he'.1, he'.2⟩
end ThreeFlow
