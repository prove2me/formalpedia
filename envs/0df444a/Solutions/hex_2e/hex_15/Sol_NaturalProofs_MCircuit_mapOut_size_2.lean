-- Prove2me | solution 2 for NaturalProofs.MCircuit.mapOut_size
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:24.621339+00:00
-- url     : https://prove2.me/submissions/baf76fe1-fd0b-43df-a5f0-a6bbdf73a757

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
