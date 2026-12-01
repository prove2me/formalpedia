-- Prove2me | solution 1 for SixFlow.MG.bd_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:59:30.027416+00:00
-- url     : https://prove2.me/submissions/c15f4d0f-2ae0-46e3-94c2-c31eb5feeddf

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG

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
theorem _root_.solution {f g : E → A} (h : ∀ e ∈ M.act, f e = g e) : M.bd f = M.bd g := by
  funext v
  exact sum_congr rfl fun e he => by rw [h e he]
end SixFlow.MG
