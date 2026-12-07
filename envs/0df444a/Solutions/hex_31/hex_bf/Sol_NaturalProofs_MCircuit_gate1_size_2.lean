-- Prove2me | solution 2 for NaturalProofs.MCircuit.gate1_size
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:19.765728+00:00
-- url     : https://prove2.me/submissions/f7fb7f9f-9000-4f34-96b1-26fcd56d2ba2

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (g : Gate α) : (gate1 g).size = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
