-- Prove2me | solution 3 for KneserColouring.signType_neg_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:11:57.458857+00:00
-- url     : https://prove2.me/submissions/461918de-ecb3-4898-b8a6-b12f2357ea06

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
