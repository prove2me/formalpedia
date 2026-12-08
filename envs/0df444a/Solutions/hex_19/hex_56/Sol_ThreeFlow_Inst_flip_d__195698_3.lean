-- Prove2me | solution 3 for ThreeFlow.Inst.flip_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:21.275573+00:00
-- url     : https://prove2.me/submissions/ac97fc88-3dcf-417b-8c29-9395a6a81146

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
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
theorem solution (e : E) (A : Finset V) : (I.flip e).d A = I.d A := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold I.flip; try unfold I.d; first | rfl | ring | abel | norm_num | simp_all | grind)
