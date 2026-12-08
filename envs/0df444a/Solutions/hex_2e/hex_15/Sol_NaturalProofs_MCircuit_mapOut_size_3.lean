-- Prove2me | solution 3 for NaturalProofs.MCircuit.mapOut_size
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:13.529867+00:00
-- url     : https://prove2.me/submissions/79c8f83c-717e-4f5a-9327-e1170baf4b61

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (g : δ → γ) (C : MCircuit α γ) : (C.mapOut g).size = C.size := by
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
  | (try unfold C.mapOut; try unfold size; try unfold C.size; first | rfl | ring | abel | norm_num | simp_all | grind)
