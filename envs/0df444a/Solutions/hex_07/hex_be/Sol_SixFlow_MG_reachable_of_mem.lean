-- Prove2me | solution 1 for SixFlow.MG.reachable_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:49.096061+00:00
-- url     : https://prove2.me/submissions/60d5770f-ebe1-4cc2-813c-7e245fe085d5

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_5e.hex_f4.Thm_SixFlow_MG_shadow_adj

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution {Q : Finset E} {e : E} (he : e ∈ Q) :
    (M.shadow Q).Reachable (M.src e) (M.tgt e) := by
  by_cases h : M.src e = M.tgt e
  · rw [h]
  · exact Adj.reachable (shadow_adj.mpr ⟨⟨e, he, rfl⟩, h⟩)
end SixFlow.MG
