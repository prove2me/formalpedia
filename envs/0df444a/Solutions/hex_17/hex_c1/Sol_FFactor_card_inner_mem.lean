-- Prove2me | solution 1 for FFactor.card_inner_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T06:02:03.205851+00:00
-- url     : https://prove2.me/submissions/64335e46-aec8-44f8-9ae8-d0a9cdd77a1a

module
public import Mathlib
public import Definitions.hex_d1.hex_46.Def_FFactorLib_FFactorDefs
public import Definitions.hex_8a.hex_07.Def_FFactorLib_FFactorSuff
public import Definitions.hex_54.hex_6c.Def_FFactorLib_FFactorCount
public import Theorems.hex_71.hex_57.Thm_FFactor_card_inner_fiber
public import Theorems.hex_5f.hex_76.Thm_FFactor_gadget_adj_inl_inl
public import Theorems.hex_bb.hex_59.Thm_FFactor_gadget_adj_inl_inr
public import Theorems.hex_aa.hex_65.Thm_FFactor_gadget_adj_inr_inl
public import Theorems.hex_99.hex_0c.Thm_FFactor_gadget_adj_inr_inr
public import Theorems.hex_4c.hex_ea.Thm_FFactor_home_inl
public import Theorems.hex_44.hex_51.Thm_FFactor_home_inr
public import Theorems.hex_9c.hex_6d.Thm_FFactor_mem_del_verts
attribute [local simp] FFactor.gadget_adj_inl_inl
attribute [local simp] FFactor.gadget_adj_inl_inr
attribute [local simp] FFactor.gadget_adj_inr_inl
attribute [local simp] FFactor.gadget_adj_inr_inr
attribute [local simp] FFactor.home_inl
attribute [local simp] FFactor.home_inr
attribute [local simp] FFactor.mem_del_verts



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph Classical
open FFactor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {f : V → ℕ}
  {U : Set (GV G f)}
namespace FFactor
theorem _root_.solution (s0 : Finset V) :
    #{p : Σ v : V, Fin (G.degree v - f v) | p.1 ∈ s0} = ∑ v ∈ s0, (G.degree v - f v) := by
  rw [card_eq_sum_card_fiberwise (s := {p : Σ v : V, Fin (G.degree v - f v) | p.1 ∈ s0})
    (f := fun p : Σ v : V, Fin (G.degree v - f v) => p.1) (t := s0)
    (fun p hp => (mem_filter.mp hp).2)]
  refine sum_congr rfl (fun v hv => ?_)
  rw [← card_inner_fiber (f := f) v, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ hv, h⟩
end FFactor
