-- Prove2me | solution 3 for NaturalProofs.MCircuit.ofCircuit_size
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:14.598082+00:00
-- url     : https://prove2.me/submissions/8c186ba1-21d1-4cbd-81fe-14847d349aff

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (C : Circuit α) : (ofCircuit C).size = C.size := by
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
  | (try unfold ofCircuit; try unfold size; try unfold C.size; first | rfl | ring | abel | norm_num | simp_all | grind)
