-- Prove2me | solution 1 for SixFlow.MG.bd_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:48.50086+00:00
-- url     : https://prove2.me/submissions/dcad2f39-97a8-4627-a070-a978fca3f1d1

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_89.hex_ef.Thm_SixFlow_MG_bd_add
public import Theorems.hex_fd.hex_9a.Thm_SixFlow_MG_bd_neg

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
theorem _root_.solution (f g : E → A) : M.bd (f - g) = M.bd f - M.bd g := by
  rw [sub_eq_add_neg, bd_add, bd_neg, ← sub_eq_add_neg]
end SixFlow.MG
