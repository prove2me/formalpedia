-- Prove2me | solution 1 for SixFlow.MG.sum_bd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:59:49.043452+00:00
-- url     : https://prove2.me/submissions/10f2f049-8974-4e3f-a1dc-f1f87fdc90d5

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
theorem _root_.solution (f : E → A) : ∑ v, M.bd f v = 0 := by
  simp only [bd]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_sub_distrib]
  simp
end SixFlow.MG
