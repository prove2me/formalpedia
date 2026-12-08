-- Prove2me | solution 3 for QuadraticFloor.chi3_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:58.326667+00:00
-- url     : https://prove2.me/submissions/6434cb3c-1512-4fe0-92ba-ae696afa902e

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
