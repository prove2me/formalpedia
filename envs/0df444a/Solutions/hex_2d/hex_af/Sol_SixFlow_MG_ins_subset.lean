-- Prove2me | solution 1 for SixFlow.MG.ins_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:54.08134+00:00
-- url     : https://prove2.me/submissions/e8e7232d-2d11-404b-a679-f3720317e271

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
theorem _root_.solution (T : Finset V) : M.ins T ⊆ M.act := filter_subset _ _
end SixFlow.MG
