-- Prove2me | solution 1 for SixFlow.MG.zmod2_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:29.996963+00:00
-- url     : https://prove2.me/submissions/3098219c-e9a1-44e3-9fcc-82cc358ac38f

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
theorem _root_.solution (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl
end SixFlow.MG
