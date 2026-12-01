-- Prove2me | solution 1 for ThreeFlow.Inst.ebtw_le_of_filter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:35:42.590913+00:00
-- url     : https://prove2.me/submissions/24158249-a354-43cc-beea-0b876153085c

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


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
theorem _root_.solution (M : MG V E) {u : V} {Y : Finset V} (huY : u ∉ Y) (F : Finset E)
    (hF : ∀ e ∈ M.cut {u}, other M u e ∈ Y → e ∈ F) : ebtw M {u} Y ≤ F.card := by
  unfold ebtw
  refine card_le_card fun e he => ?_
  rw [mem_filter] at he
  have hcut : e ∈ M.cut {u} := by
    rw [MG.mem_cut]
    refine ⟨he.1, ?_⟩
    rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, fun h => huY ((mem_singleton.mp h) ▸ h2)⟩
    · exact Or.inr ⟨fun h => huY ((mem_singleton.mp h) ▸ h1), h2⟩
  refine hF e hcut ?_
  unfold other
  rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos (mem_singleton.mp h1)]
    exact h2
  · rw [if_neg (show M.src e ≠ u from fun h => huY (h ▸ h1))]
    exact h1
end ThreeFlow.Inst
