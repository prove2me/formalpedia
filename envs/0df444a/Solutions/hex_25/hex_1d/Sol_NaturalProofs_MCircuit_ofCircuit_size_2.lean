-- Prove2me | solution 2 for NaturalProofs.MCircuit.ofCircuit_size
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:26.743487+00:00
-- url     : https://prove2.me/submissions/d4741a8d-6673-4378-b748-70351ba98c66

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
