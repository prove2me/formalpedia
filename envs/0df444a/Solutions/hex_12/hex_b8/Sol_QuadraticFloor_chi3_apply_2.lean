-- Prove2me | solution 2 for QuadraticFloor.chi3_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:22.932767+00:00
-- url     : https://prove2.me/submissions/f7257048-a369-4d3e-99ae-301874be8ebb

module
public import Definitions.hex_34.hex_e6.Def_QuadraticFloor_SquareClass
public import Definitions.hex_64.hex_94.Def_QuadraticFloor_Corollaries
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
theorem solution (x : ℕ) : chi3 (x : ZMod 3) = (legendreSym 3 x : ℂ) := by 
  rfl
