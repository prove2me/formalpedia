-- Prove2me | solution 2 for KneserColouring.signType_neg_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:07.083283+00:00
-- url     : https://prove2.me/submissions/88d9c954-bc94-48f2-aa8f-34d0ce6dbf6f

module
public import Mathlib
public import Definitions.hex_f2.hex_a5.Def_KneserLib_AltSets
public import Definitions.hex_1f.hex_e4.Def_KneserLib_TuckerRooms
public import Definitions.hex_91.hex_30.Def_KneserLib_TuckerParity
set_option autoImplicit true
@[expose] public section
public section
open KneserColouring
open Finset
variable {n : ℕ}
theorem solution (s : SignType) : -s ≠ 0 ↔ s ≠ 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
