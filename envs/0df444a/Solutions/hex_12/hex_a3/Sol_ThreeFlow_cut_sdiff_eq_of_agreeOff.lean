-- Prove2me | solution 1 for ThreeFlow.cut_sdiff_eq_of_agreeOff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:04:17.701147+00:00
-- url     : https://prove2.me/submissions/008f1663-41de-4936-b8bc-1997c89fec64

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M M' : MG V E} {F : Finset E} (h : AgreeOff M M' F)
    (A : Finset V) : (M.cut A) \ F = (M'.cut A) \ F := by
  ext e
  simp only [mem_sdiff, mem_cut_iff_crosses, Crosses]
  constructor
  · rintro ⟨⟨ha, hc⟩, hF⟩
    obtain ⟨h1, h2⟩ := h e hF
    obtain ⟨hs, ht⟩ := h2 ha
    exact ⟨⟨h1.mp ha, by rwa [← hs, ← ht]⟩, hF⟩
  · rintro ⟨⟨ha, hc⟩, hF⟩
    obtain ⟨h1, h2⟩ := h e hF
    obtain ⟨hs, ht⟩ := h2 (h1.mpr ha)
    exact ⟨⟨h1.mpr ha, by rwa [hs, ht]⟩, hF⟩
end ThreeFlow
